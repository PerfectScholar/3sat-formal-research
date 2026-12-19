import ResidualCyclicWindowProjectedAffine
import ResidualAffineBinaryAbsorption
import ResidualConsequenceClosure

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table value words words_complete)
open ScopeConsistency (Tables Word Models Reads)
open ScopeAffineSamples (visible)
open ScopeAffineFeedback (projectFor testWord testWord_exact)
open SameScopeTrim.BinaryClosure (wordFits wordFits_exact)
open ConsequenceClosure (signedNames shortWords mem_shortWords)

set_option maxHeartbeats 3500000

abbrev Item := List Nat × List Word × CNF Nat
abbrev Plan := List Item

def catalog (ns : List Nat) : CNF Nat := shortWords (signedNames ns) 2

theorem catalog_spec (ns : List Nat) (r : Clause Nat) :
    r ∈ catalog ns ↔ r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ ns := by
  rw [catalog,mem_shortWords]
  have signed (l : Literal Nat) : l ∈ signedNames ns ↔ l.1 ∈ ns := by
    rcases l with ⟨v,b⟩
    cases b <;> simp [signedNames,List.mem_flatMap]
  exact and_congr_right' ⟨fun h l hl => (signed l).mp (h hl),
    fun h _ hl => (signed _).mpr (h _ hl)⟩

def allowedWords (t : Table) (inside : List Word) : List Word := inside.filter (wordFits t)
def forbiddenWords (t : Table) (inside : List Word) : List Word := inside.filter (fun w => !wordFits t w)

def candidate (ns : List Nat) (yes no : List Word) (r : Clause Nat) : Bool :=
  yes.all (fun w => r.eval (value ns w)) && no.any (fun w => !r.eval (value ns w))

def inspect (t : Table) (inside : List Word) : Item :=
  let no := forbiddenWords t inside
  (t.1,no,(catalog t.1).filter (candidate t.1 (allowedWords t inside) no))

def feasible (g : XORSAT.System) (t : Table) : List Word :=
  let p := projectFor g t
  words.filter (testWord p t)

def prepare (g : XORSAT.System) (ts : Tables) : Plan :=
  ts.map fun t => inspect t (feasible g t)

def uses (keep : List Nat) (r : Clause Nat) : Bool := r.all fun l => keep.contains l.1

def localRows (keep : List Nat) (i : Item) : CNF Nat := i.2.2.filter (uses keep)

def checked (keep : List Nat) (i : Item) : Bool :=
  i.2.1.all fun w => (localRows keep i).any (fun r => !r.eval (value i.1 w))

def check (plan : Plan) (keep : List Nat) : Bool := plan.all (checked keep)

def emit (plan : Plan) (keep : List Nat) : CNF Nat := plan.flatMap (localRows keep)

private theorem reads_agree {t : Table} {a b : Nat → Bool}
    (same : ∀ v ∈ t.1,a v = b v) : Reads t a ↔ Reads t b := by
  constructor
  · rintro ⟨w,used,h⟩
    exact ⟨w,used,fun v hv => (h v hv).trans (same v hv)⟩
  · rintro ⟨w,used,h⟩
    exact ⟨w,used,fun v hv => (h v hv).trans (same v hv).symm⟩

private theorem uses_iff (keep : List Nat) (r : Clause Nat) :
    uses keep r = true ↔ ∀ l ∈ r,l.1 ∈ keep := by
  simp [uses,List.all_eq_true]

private theorem local_mem {keep : List Nat} {t : Table} {inside : List Word} {r : Clause Nat} :
    r ∈ localRows keep (inspect t inside) ↔
      (r.length ≤ 2 ∧ (∀ l ∈ r,l.1 ∈ t.1)) ∧
      ((∀ w ∈ allowedWords t inside,r.eval (value t.1 w) = true) ∧
       ∃ w ∈ forbiddenWords t inside,r.eval (value t.1 w) = false) ∧
      (∀ l ∈ r,l.1 ∈ keep) := by
  simp only [localRows,inspect,List.mem_filter,catalog_spec,candidate,Bool.and_eq_true,
    List.all_eq_true,List.any_eq_true,Bool.not_eq_true',uses_iff]
  tauto

private theorem word_eval {r : Clause Nat} {t : Table} {w : Word} {a : Nat → Bool}
    (scope : ∀ l ∈ r,l.1 ∈ t.1) (same : ∀ v ∈ t.1,value t.1 w v = a v) :
    r.eval (value t.1 w) = r.eval a :=
  Clause.eval_congr fun l hl => same l.1 (scope l hl)

def ExactLocal (g : XORSAT.System) (t : Table) (rows : CNF Nat) : Prop :=
  ∀ a : Nat → Bool,g.Holds a → (rows.eval (a ∘ visible) = true ↔ Reads t (a ∘ visible))

theorem checked_exact {g : XORSAT.System} {t : Table} {keep : List Nat}
    (small : t.1.length ≤ 3) (hit : checked keep (inspect t (feasible g t)) = true) :
    ExactLocal g t (localRows keep (inspect t (feasible g t))) := by
  intro a holds
  obtain ⟨w, listed, same⟩ := words_complete t.1 small (a ∘ visible)
  have inGuide : w ∈ feasible g t := List.mem_filter.mpr
    ⟨listed,(testWord_exact g t w).mpr ⟨a,holds,fun v hv => (same v hv).symm⟩⟩
  have read : wordFits t w = true ↔ Reads t (a ∘ visible) :=
    (wordFits_exact t w).trans (reads_agree same)
  constructor
  · intro passes
    by_cases fit : wordFits t w = true
    · exact read.mp fit
    · have bad : w ∈ forbiddenWords t (feasible g t) :=
        List.mem_filter.mpr ⟨inGuide,by simpa using fit⟩
      obtain ⟨r,hr,fails⟩ := List.any_eq_true.mp (List.all_eq_true.mp hit w bad)
      have yes := (CNF.eval_eq_true_iff ..).mp passes r hr
      have eq := word_eval (local_mem.mp hr).1.2 same
      change !r.eval (value t.1 w) = true at fails
      simp [eq,yes] at fails
  · intro model
    have good : w ∈ allowedWords t (feasible g t) := List.mem_filter.mpr ⟨inGuide,read.mpr model⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    have spec := local_mem.mp used
    exact (word_eval spec.1.2 same).symm.trans (spec.2.1.1 w good)

theorem checked_complete {g : XORSAT.System} {t : Table} {keep : List Nat} {rows : CNF Nat}
    (bounded : ∀ r ∈ rows,r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ t.1 ∧ l.1 ∈ keep)
    (exactRows : ExactLocal g t rows) :
    checked keep (inspect t (feasible g t)) = true := by
  apply List.all_eq_true.mpr
  intro w bad
  obtain ⟨inside,miss⟩ := List.mem_filter.mp bad
  have misses : ¬ Reads t (value t.1 w) := by
    intro read
    simp [(wordFits_exact t w).mpr read] at miss
  obtain ⟨a,holds,agrees⟩ := (testWord_exact g t w).mp (List.mem_filter.mp inside).2
  have same : ∀ v ∈ t.1,value t.1 w v = (a ∘ visible) v := fun v hv => (agrees v hv).symm
  have reject : ¬ rows.eval (a ∘ visible) = true :=
    fun yes => misses ((reads_agree same).mpr ((exactRows a holds).mp yes))
  have someRow : ∃ r ∈ rows,r.eval (a ∘ visible) = false := by
    by_contra! no
    apply reject
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr => Bool.eq_true_of_not_eq_false (no r hr)
  obtain ⟨r,hr,fails⟩ := someRow
  have s := bounded r hr
  have within : ∀ l ∈ r,l.1 ∈ t.1 := fun l hl => (s.2 l hl).1
  have failsWord := (word_eval within same).trans fails
  apply List.any_eq_true.mpr
  refine ⟨r,local_mem.mpr ⟨⟨s.1,within⟩,⟨?_,⟨w,bad,failsWord⟩⟩,fun l hl => (s.2 l hl).2⟩,
    by change !r.eval (value t.1 w) = true
       simp [failsWord]⟩
  intro u good
  obtain ⟨feas,fit⟩ := List.mem_filter.mp good
  obtain ⟨b,sat,agree⟩ := (testWord_exact g t u).mp (List.mem_filter.mp feas).2
  have eq : ∀ v ∈ t.1,value t.1 u v = (b ∘ visible) v := fun v hv => (agree v hv).symm
  exact (word_eval within eq).trans ((CNF.eval_eq_true_iff ..).mp
    ((exactRows b sat).mpr ((reads_agree eq).mp ((wordFits_exact t u).mp fit))) r hr)

theorem check_exact {g : XORSAT.System} {ts : Tables} {keep : List Nat}
    (small : ProjectedAffine.Small ts) (hit : check (prepare g ts) keep = true)
    (a : Nat → Bool) (holds : g.Holds a) :
    (emit (prepare g ts) keep).eval (a ∘ visible) = true ↔ Models ts (a ∘ visible) := by
  constructor
  · intro all t used
    let i := inspect t (feasible g t)
    have hi : i ∈ prepare g ts := List.mem_map_of_mem used
    apply (checked_exact (small t used) (List.all_eq_true.mp hit i hi) a holds).mp
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp
      all r (List.mem_flatMap.mpr ⟨i,hi,hr⟩)
  · intro all
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,hi,used⟩ := List.mem_flatMap.mp hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
    exact (CNF.eval_eq_true_iff ..).mp
      ((checked_exact (small t ht) (List.all_eq_true.mp hit _ (List.mem_map_of_mem ht)) a holds).mpr
        (all t ht)) r used

theorem check_mono {plan : Plan} {a b : List Nat} (sub : a ⊆ b)
    (yes : check plan a = true) : check plan b = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨r,hr,miss⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp yes i hi) w hw)
  obtain ⟨listed,names⟩ := List.mem_filter.mp hr
  have within := (uses_iff _ _).mp names
  exact List.any_eq_true.mpr ⟨r,List.mem_filter.mpr ⟨listed,
    (uses_iff _ _).mpr (fun l hl => sub (within l hl))⟩,miss⟩

def eraseName (keep : List Nat) (v : Nat) : List Nat := keep.filter (· != v)

theorem erase_sublist (keep : List Nat) (v : Nat) : (eraseName keep v).Sublist keep :=
  List.filter_sublist

private theorem erase_mono {a b : List Nat} (sub : a ⊆ b) (v : Nat) :
    eraseName a v ⊆ eraseName b v := by
  intro x hx
  obtain ⟨inside,noteq⟩ := List.mem_filter.mp hx
  exact List.mem_filter.mpr ⟨sub inside,noteq⟩

def pick (plan : Plan) (keep : List Nat) (v : Nat) : List Nat :=
  let trial := eraseName keep v
  if check plan trial then trial else keep

theorem pick_sublist (plan : Plan) (keep : List Nat) (v : Nat) :
    (pick plan keep v).Sublist keep := by
  dsimp only [pick]
  split
  · exact erase_sublist _ _
  · exact List.Sublist.refl _

def support (plan : Plan) (initial : List Nat) : List Nat := initial.foldl (pick plan) initial

theorem support_spec {plan : Plan} {initial : List Nat} (starts : check plan initial = true) :
    check plan (support plan initial) = true ∧ support plan initial ⊆ initial ∧
      ∀ v ∈ support plan initial,check plan (eraseName (support plan initial) v) = false := by
  have run (order keep : List Nat) (ok : check plan keep = true) :
      check plan (order.foldl (pick plan) keep) = true ∧ order.foldl (pick plan) keep ⊆ keep ∧
        ∀ v ∈ order,v ∈ order.foldl (pick plan) keep →
          check plan (eraseName (order.foldl (pick plan) keep) v) = false := by
    induction order generalizing keep with
    | nil => simp [ok]
    | cons x xs ih =>
      have kept : check plan (pick plan keep x) = true := by
        dsimp only [pick]
        split <;> assumption
      obtain ⟨yes,sub,failed⟩ := ih (pick plan keep x) kept
      have smaller : xs.foldl (pick plan) (pick plan keep x) ⊆ keep :=
        fun _ hv => (pick_sublist plan keep x).subset (sub hv)
      refine ⟨yes,smaller,?_⟩
      intro v considered stays
      rcases List.mem_cons.mp considered with rfl | tail
      · cases h : check plan (eraseName keep v) with
        | false =>
          cases test : check plan (eraseName (xs.foldl (pick plan) (pick plan keep v)) v) with
          | false => exact test
          | true => exact Bool.noConfusion (h.symm.trans (check_mono (erase_mono smaller v) test))
        | true =>
          have left := sub stays
          have chosen : pick plan keep v = eraseName keep v := by simp [pick,h]
          rw [chosen] at left
          simp [eraseName] at left
      · exact failed v tail stays
  obtain ⟨yes,sub,necessary⟩ := run initial initial starts
  exact ⟨yes,sub,fun v hv => necessary v (sub hv) hv⟩

def labels (ts : Tables) : List Nat := (ts.flatMap Prod.fst).dedup

def finish (ts : Tables) : Option Bool :=
  let g := ProjectedAffine.guide ts
  let plan := prepare g ts
  let initial := labels ts
  if check plan initial then
    AffineBinaryAbsorption.solveBinary (g,(emit plan (support plan initial)).relabel visible)
  else none

theorem finish_exact {ts : Tables} {answer : Bool} (small : ProjectedAffine.Small ts)
    (out : finish ts = some answer) : answer = true ↔ ∃ a,Models ts a := by
  dsimp only [finish] at out
  split at out
  · rename_i checked
    refine (AffineBinaryAbsorption.solveBinary_exact out).trans ⟨?_,?_⟩
    · rintro ⟨a,holds,sat⟩
      rw [CNF.eval_relabel] at sat
      exact ⟨a ∘ visible,(check_exact small (support_spec checked).1 a holds).mp sat⟩
    · rintro ⟨a,sat⟩
      obtain ⟨b,holds,same⟩ := ProjectedAffine.guide_accepts sat
      have agree : b ∘ visible = a := funext same
      refine ⟨b,holds,?_⟩
      rw [CNF.eval_relabel]
      exact (check_exact small (support_spec checked).1 b holds).mpr (agree.symm ▸ sat)
  · contradiction

def solveTables (ts : Tables) : Option Bool := finish (ProjectedAffine.close ts)

theorem solveTables_exact {ts : Tables} {answer : Bool} (small : ProjectedAffine.Small ts)
    (out : solveTables ts = some answer) : answer = true ↔ ∃ a,Models ts a :=
  (finish_exact (ProjectedAffine.close_small small) out).trans (exists_congr (ProjectedAffine.close_exact ts))

#print axioms checked_exact
#print axioms checked_complete
#print axioms check_exact
#print axioms support_spec
#print axioms solveTables_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary
