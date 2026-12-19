import ResidualIncidenceSaturatedNative
import ResidualPhaseChoicePathExact

/-! Compile four exterior conjunctions relative to one shared binary frame. -/
namespace CanonicalResidual.FourCube.Context

open Cslib.Logic.PL ProjectionWidth
open BoundaryStates (Fits MajorityClosed)
open ConsequenceClosure (signedNames signedNames_mem shortWords mem_shortWords)
local notation "opposite" => Unate.flip

abbrev Query := CNF Nat × Quad
abbrev Binary (f : CNF Nat) := ∀ r ∈ f, r.length ≤ 2

abbrev Trial := CNF Nat × Clause Nat × CNF Nat

def escape (fuel : Nat) (p : Trial) : Bool :=
  if BinaryAffine.blocked p.1 p.2.1 then false else
  match fuel,p.2.2 with
  | _,[] => true
  | 0,_::_ => false
  | k+1,t::rest => t.any (fun l => escape k (p.1,opposite l :: p.2.1,rest))

private theorem fit_append (a : Nat → Bool) (l r : Clause Nat) :
    Fits a (l++r) ↔ Fits a l ∧ Fits a r := by
  simp only [Fits,List.forall_mem_append]

private theorem fit_cons (a : Nat → Bool) (l : Literal Nat) (ts : Clause Nat) :
    Fits a (l::ts) ↔ Fits a [l] ∧ Fits a ts := fit_append a [l] ts

private theorem fails_term (a : Nat → Bool) (t : Clause Nat) :
    ¬ Fits a t ↔ ∃ l ∈ t, Fits a [opposite l] := by
  have bad (l : Literal Nat) : Fits a [opposite l] ↔ a l.1 ≠ l.2 := by
    obtain ⟨v,b⟩ := l
    cases b <;> cases h : a v <;> simp [Fits,Unate.flip,h]
  simp only [bad]
  change (¬ ∀ l ∈ t, a l.1 = l.2) ↔ _
  push Not
  rfl

theorem escape_exact {base : CNF Nat} {alphabet : Clause Nat} (thin : Binary base)
    (fuel : Nat) (todo : CNF Nat) (fits : todo.length ≤ fuel)
    (scope : ∀ t ∈ todo, t ⊆ alphabet) (pins : Clause Nat)
    (placed : ∀ l ∈ pins, opposite l ∈ alphabet) :
    escape fuel (BinaryAffine.summary base alphabet,pins,todo) = true ↔
      ∃ a : Nat → Bool, base.eval a = true ∧ Fits a pins ∧ ∀ t ∈ todo, ¬ Fits a t := by
  induction fuel generalizing todo pins with
  | zero =>
    have eq : todo = [] := List.length_eq_zero_iff.mp (by omega)
    subst todo
    cases b : BinaryAffine.blocked (BinaryAffine.summary base alphabet) pins
    · have has := (ChoicePath.unblocked_iff thin placed).mp b
      simpa [escape,b] using has
    · have no := (BinaryAffine.summary_blocks_iff thin placed).mp b
      simp [escape,b,no]
  | succ k ih =>
    cases b : BinaryAffine.blocked (BinaryAffine.summary base alphabet) pins
    · cases todo with
      | nil =>
        have has := (ChoicePath.unblocked_iff thin placed).mp b
        simpa [escape,b] using has
      | cons t ts =>
        have enough : ts.length ≤ k := by simpa using fits
        have sub (u : Clause Nat) (hu : u ∈ ts) := scope u (List.mem_cons_of_mem _ hu)
        have next (l : Literal Nat) (found : l ∈ t) :
            ∀ m ∈ opposite l :: pins, opposite m ∈ alphabet := by
          intro m member
          rcases List.mem_cons.mp member with rfl | old
          · rw [BinaryAffine.flip_involutive]
            exact scope t List.mem_cons_self found
          · exact placed m old
        simp only [escape,b,Bool.false_eq_true,ite_false,List.any_eq_true,List.forall_mem_cons]
        constructor
        · rintro ⟨l,hl,pass⟩
          obtain ⟨a,ok,fit,miss⟩ := (ih ts enough sub (opposite l::pins) (next l hl)).mp pass
          obtain ⟨new,keep⟩ := (fit_cons ..).mp fit
          exact ⟨a,ok,keep,(fails_term a t).mpr ⟨l,hl,new⟩,miss⟩
        · rintro ⟨a,ok,keep,fail,miss⟩
          obtain ⟨l,hl,new⟩ := (fails_term a t).mp fail
          exact ⟨l,hl,(ih ts enough sub (opposite l::pins) (next l hl)).mpr
            ⟨a,ok,(fit_cons ..).mpr ⟨new,keep⟩,miss⟩⟩
    · have no := (BinaryAffine.summary_blocks_iff thin placed).mp b
      cases todo <;> simp only [escape,b,ite_true,Bool.false_eq_true] <;>
        exact ⟨False.elim,fun ⟨a,ok,pins,_⟩ => no ⟨a,ok,pins⟩⟩

def scopeNames (q : Query) : List Nat := (q.1 ++ terms q.2).distinctVars

def alphabet (q : Query) : Clause Nat := signedNames (scopeNames q)

def candidates (q : Query) : CNF Nat := shortWords (alphabet q) 2

def Holds (q : Query) (a : Nat → Bool) : Prop := q.1.eval a = true ∧ Models q.2 a

def accepted (p : CNF Nat × Quad) (r : Clause Nat) : Bool :=
  (terms p.2).all fun t => BinaryAffine.blocked p.1 (t ++ r.map opposite)

def summary (q : Query) : CNF Nat :=
  (candidates q).filter (accepted (BinaryAffine.summary q.1 (alphabet q),q.2))

private theorem source_lit {q : Query} {r : Clause Nat} (used : r ∈ q.1 ++ terms q.2) {l : Literal Nat}
    (inside : l ∈ r) : l.1 ∈ scopeNames q :=
  CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,inside⟩)

private theorem base_candidate {q : Query} (wide : Binary q.1) {r : Clause Nat} (used : r ∈ q.1) :
    r ∈ candidates q := mem_shortWords.mpr ⟨wide r used,
      fun _l hl => signedNames_mem.mpr (source_lit (List.mem_append_left _ used) hl)⟩

private theorem term_forward {q : Query} {t : Term} (used : t ∈ terms q.2) : t ⊆ alphabet q :=
  fun _ hl => signedNames_mem.mpr (source_lit (List.mem_append_right _ used) hl)

private theorem term_flip {q : Query} {t : Term} (used : t ∈ terms q.2) {l : Literal Nat} (found : l ∈ t) :
    opposite l ∈ alphabet q := signedNames_mem.mpr (source_lit (List.mem_append_right _ used) found)

theorem accepted_exact {q : Query} (wide : Binary q.1) {r : Clause Nat} (fit : r ⊆ alphabet q) :
    accepted (BinaryAffine.summary q.1 (alphabet q),q.2) r = true ↔ ∀ a, Holds q a → r.eval a = true := by
  have scope (t : Term) (ht : t ∈ terms q.2) : ∀ l ∈ t ++ r.map opposite, opposite l ∈ alphabet q := by
    intro l hl
    rcases List.mem_append.mp hl with fromTerm | fromRow
    · exact term_flip ht fromTerm
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp fromRow
      rw [BinaryAffine.flip_involutive]
      exact fit hm
  simp only [accepted,List.all_eq_true]
  constructor
  · rintro all a ⟨model,t,ht,has⟩
    cases state : r.eval a
    · have blocked := (BinaryAffine.summary_blocks_iff wide (scope t ht)).mp (all t ht)
      exact (blocked ⟨a,model,(fit_append ..).mpr ⟨has,(BinaryAffine.pins_miss ..).mpr state⟩⟩).elim
    · rfl
  · intro all t ht
    apply (BinaryAffine.summary_blocks_iff wide (scope t ht)).mpr
    rintro ⟨a,model,has⟩
    obtain ⟨fitT,fitR⟩ := (fit_append ..).mp has
    have bad := (BinaryAffine.pins_miss ..).mp fitR
    exact Bool.false_ne_true (bad.symm.trans (all a ⟨model,t,ht,fitT⟩))

theorem summary_member {q : Query} (wide : Binary q.1) {r : Clause Nat} : r ∈ summary q ↔
    r ∈ candidates q ∧ (∀ a, Holds q a → r.eval a = true) := by
  rw [summary,List.mem_filter]
  exact and_congr_right fun found => accepted_exact wide (mem_shortWords.mp found).2

theorem summary_width (q : Query) : Binary (summary q) := fun _ h =>
  (mem_shortWords.mp (List.mem_filter.mp h).1).1

theorem summary_sound {q : Query} (wide : Binary q.1) {a : Nat → Bool} (holds : Holds q a) :
    (summary q).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr (fun _ hr => (summary_member wide).mp hr |>.2 a holds)

theorem summary_base {q : Query} (wide : Binary q.1) {a : Nat → Bool} (holds : (summary q).eval a = true) :
    q.1.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  exact (CNF.eval_eq_true_iff ..).mp holds r ((summary_member wide).mpr
    ⟨base_candidate wide used,fun b yes => (CNF.eval_eq_true_iff ..).mp yes.1 r used⟩)

theorem summary_is_its_table {q : Query} (wide : Binary q.1) :
    BinaryAffine.summary (summary q) (alphabet q) = summary q := by
  change (candidates q).filter _ = (candidates q).filter _
  apply List.filter_congr
  intro r used
  apply Bool.eq_iff_iff.mpr
  rw [JointPivot.implies_spec _ _ (summary_width q),accepted_exact wide (mem_shortWords.mp used).2]
  simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true]
  exact ⟨fun f a ok => f a (summary_sound wide ok),
    fun f a model => (CNF.eval_eq_true_iff ..).mp model r ((summary_member wide).mpr ⟨used,f⟩)⟩

theorem witness_exact {q : Query} (wide : Binary q.1) :
    escape 4 (summary q,[],terms q.2) = true ↔ ∃ a, (summary q).eval a = true ∧ ¬ Holds q a := by
  have e := escape_exact (summary_width q) (alphabet := alphabet q) 4 (terms q.2) (by rfl)
    (fun _ h => term_forward h) [] (by simp)
  rw [summary_is_its_table wide] at e
  rw [e]
  apply exists_congr
  intro a
  have e1 : (∀ t ∈ terms q.2, ¬ Fits a t) ↔ ¬ Models q.2 a := by
    simp only [Models,not_exists,not_and]
  have empty : Fits a [] := by simp [Fits]
  simp only [empty,true_and]
  exact and_congr_right fun model => by simp [e1,Holds,summary_base wide model]

def widthCheck (b : CNF Nat) : Bool := b.all fun r => decide (r.length ≤ 2)

theorem widthCheck_exact (b : CNF Nat) : widthCheck b = true ↔ Binary b := by
  simp [widthCheck,List.all_eq_true]

def finish (p : CNF Nat × Quad) : Option (CNF Nat) :=
  if escape 4 (p.1,[],terms p.2) then none else some p.1

def synth (q : Query) : Option (CNF Nat) :=
  if widthCheck q.1 then finish (summary q,q.2) else none

theorem synth_exact {q : Query} {h : CNF Nat} (found : synth q = some h) :
    Binary h ∧ ∀ a, h.eval a = true ↔ Holds q a := by
  unfold synth at found
  split at found
  · rename_i short
    have wide := (widthCheck_exact _).mp short
    unfold finish at found
    split at found
    · contradiction
    · rename_i no
      cases Option.some.inj found
      refine ⟨summary_width q,fun a => ⟨fun yes => ?_,summary_sound wide⟩⟩
      by_contra bad
      exact no ((witness_exact wide).mpr ⟨a,yes,bad⟩)
  · contradiction

theorem decline_no_binary {q : Query} (wide : Binary q.1) (declines : synth q = none)
    (g : CNF Nat) (short : Binary g) :
    ¬ ∀ a, GuardedCoreProjection.Projects g (scopeNames q) a ↔ Holds q a := by
  intro rep
  have maj : MajorityClosed (Holds q) := fun a b c pa pb pc => (rep _).mp
    (BinaryCoreSummary.projected_majority _ _ short a b c ((rep _).mpr pa) ((rep _).mpr pb) ((rep _).mpr pc))
  have exactOn (a : Nat → Bool) (yes : (summary q).eval a = true) : Holds q a := by
    let bindings := (scopeNames q).map fun v => (v,a v)
    have per (l : Literal Nat) (inB : l ∈ bindings) : l.1 ∈ scopeNames q ∧ a l.1 = l.2 := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp inB
      exact ⟨hv,rfl⟩
    have pair : BoundaryStates.PairTests (Holds q) bindings := by
      intro pins bound contained
      by_contra no
      let denied : Clause Nat := pins.map opposite
      have candidate : denied ∈ candidates q := mem_shortWords.mpr ⟨by simpa [denied] using bound,by
        intro l hl
        obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
        exact signedNames_mem.mpr (per m (contained m hm)).1⟩
      have called (b : Nat → Bool) : Fits b pins ↔ denied.eval b = false := by
        rw [← BinaryAffine.pins_miss]
        simp [denied,List.map_map,Function.comp_def,BinaryAffine.flip_involutive]
      have valid : ∀ b, Holds q b → denied.eval b = true := by
        intro b live
        cases verdict : denied.eval b
        · exact (no ⟨b,live,(called b).mpr verdict⟩).elim
        · rfl
      have h := (CNF.eval_eq_true_iff ..).mp yes denied ((summary_member wide).mpr ⟨candidate,valid⟩)
      have deniedAtA := (called a).mp (fun l hl => (per l (contained l hl)).2)
      exact Bool.false_ne_true (deniedAtA.symm.trans h)
    obtain ⟨b,live,agrees⟩ := BoundaryStates.extendFromPairTests (Holds q) maj bindings pair
    have agreeName (v : Nat) (hv : v ∈ scopeNames q) : b v = a v :=
      agrees _ (List.mem_map_of_mem hv)
    refine ⟨(CNF.eval_congr (fun v hv => agreeName v (CNF.mem_distinctVars.mpr (by
      obtain ⟨r,hr,s,hs⟩ := CNF.mem_vars.mp hv
      exact CNF.mem_vars.mpr ⟨r,List.mem_append_left _ hr,s,hs⟩)))).symm.trans live.1,?_⟩
    obtain ⟨t,ht,fit⟩ := live.2
    exact ⟨t,ht,fun l hl => (agreeName l.1 (source_lit (List.mem_append_right _ ht) hl)).symm.trans (fit l hl)⟩
  unfold synth at declines
  rw [(widthCheck_exact _).mpr wide] at declines
  simp only [ite_true,finish] at declines
  split at declines
  · rename_i found
    obtain ⟨a,yes,no⟩ := (witness_exact wide).mp found
    exact no (exactOn a yes)
  · contradiction

end CanonicalResidual.FourCube.Context
