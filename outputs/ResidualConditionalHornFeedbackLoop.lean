import ResidualConditionalHornFeedbackModel
import ResidualConditionalHornPortDecision
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback

open Cslib.Logic.PL Cslib.Complexity
open ConsequenceClosure (signedNames signedNames_mem shortWords mem_shortWords length_shortWords_succ)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 19500
set_option maxHeartbeats 3450000

abbrev Config := Rows × List Job × Names
abbrev State := Rows × Option Bool
abbrev Report := Option (Option Row)

def literalKey (l : Lit) : Nat := 2*l.1 + l.2.toNat

def normalize (r : Row) : Row := r.insertionSort (fun l k => literalKey l ≤ literalKey k)

theorem normalize_perm (r : Row) : (normalize r).Perm r := List.perm_insertionSort ..

private theorem literal_key_injective : Function.Injective literalKey := by
  rintro ⟨u,b⟩ ⟨v,c⟩ eq
  cases b <;> cases c <;> simp [literalKey] at eq ⊢ <;> omega

theorem normalize_perm_eq {r s : Row} (perm : r.Perm s) :
    normalize r = normalize s := by
  let ord := fun (a b : Lit) => decide (literalKey a ≤ literalKey b)
  have sorted (x : Row) : (normalize x).Pairwise (fun a b => ord a b) := by
    unfold normalize ord
    rw [← List.mergeSort_decide_eq_insertionSort
      (fun a b : Lit => literalKey a ≤ literalKey b)
      (fun _ _ _ h k => Nat.le_trans h k) (fun a b => Nat.le_total (literalKey a) (literalKey b)) x]
    exact List.pairwise_mergeSort
      (fun a b c h k => decide_eq_true_eq.mpr
        ((decide_eq_true_eq.mp h : literalKey a ≤ literalKey b).trans (decide_eq_true_eq.mp k)))
      (fun a b => by
        rcases Nat.le_total (literalKey a) (literalKey b) with h | h <;> simp [h]) x
  apply List.Perm.eq_of_pairwise (le := fun a b => ord a b) _ (sorted r) (sorted s)
    ((normalize_perm r).trans (perm.trans (normalize_perm s).symm))
  intro a b _ _ x y
  exact literal_key_injective (Nat.le_antisymm (decide_eq_true_eq.mp x) (decide_eq_true_eq.mp y))

theorem normalize_eval (r : Row) (a : Nat → Bool) : (normalize r).eval a = r.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff,(normalize_perm r).mem_iff]

def blocker (pins : List Lit) : Row := normalize (SourceTorso.deny pins)

theorem blocker_eval (pins : List Lit) (a : Nat → Bool) :
    (blocker pins).eval a = true ↔ ¬ ∀ l ∈ pins,a l.1 = l.2 := by
  rw [blocker,normalize_eval,Regional.denial]

theorem blocker_length (pins : List Lit) : (blocker pins).length = pins.length := by
  rw [blocker,(normalize_perm _).length_eq]
  exact List.length_map ..

theorem blocker_supported {pins : List Lit} {p : Names} {a : Nat → Bool}
    (subset : pins ⊆ readPins p a) {l : Lit} (seen : l ∈ blocker pins) : l.1 ∈ p := by
  obtain ⟨k,used,rfl⟩ := List.mem_map.mp ((normalize_perm _).mem_iff.mp seen)
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (subset used)
  exact hv

private theorem read_fixes {p : Names} {a : Nat → Bool} {l : Lit} (seen : l ∈ readPins p a) :
    a l.1 = l.2 := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp seen
  rfl

private theorem explanation_refutes {f : Rows} {pins core : List Lit}
    (width : WidthThree f) (unique : (pins.map Prod.fst).Nodup)
    (hit : explain f pins = some core) : core.Sublist pins ∧ ¬ Feasible f core := by
  have sweep (todo : List Lit) {chosen : List Lit}
      (names : (chosen.map Prod.fst).Nodup) (no : ¬ Feasible f chosen) :
      (todo.foldl (dropIfImpossible f) chosen).Sublist chosen ∧
        ¬ Feasible f (todo.foldl (dropIfImpossible f) chosen) := by
    induction todo generalizing chosen with
    | nil => exact ⟨List.Sublist.refl _,no⟩
    | cons l todo ih =>
      let next := dropIfImpossible f chosen l
      have sub := drop_sublist f chosen l
      have rejects : ¬ Feasible f next := by
        change ¬ Feasible f (dropIfImpossible f chosen l)
        simp only [dropIfImpossible]
        split
        next yes =>
          have part : (without chosen l).Sublist chosen := List.filter_sublist
          have law := probe_exact width ((part.map Prod.fst).nodup names) (beq_iff_eq.mp yes)
          exact fun model => Bool.noConfusion (law.mpr model)
        next => exact no
      obtain ⟨less,rejected⟩ := ih ((sub.map Prod.fst).nodup names) rejects
      exact ⟨less.trans sub,rejected⟩
  simp only [explain] at hit
  split at hit
  next yes =>
    obtain rfl := (Option.some.inj hit).symm
    exact sweep pins unique (fun model => Bool.noConfusion ((probe_exact width unique (beq_iff_eq.mp yes)).mpr model))
  next => contradiction

def inspect (a : Names) (j : Job) : Report :=
  let pins := readPins j.2 a.contains
  if probe j.1 pins == some true then some none
  else (explain j.1 pins).map (some ∘ blocker)

theorem inspect_replayed {j : Job} {a : Names} (width : WidthThree j.1) (unique : j.2.Nodup)
    (hit : inspect a j = some none) : Extends j.1 j.2 a.contains := by
  simp only [inspect] at hit
  split at hit
  next yes => exact (replay_exact width unique (beq_iff_eq.mp yes)).mp rfl
  next =>
    obtain ⟨_,_,bad⟩ := Option.map_eq_some_iff.mp hit
    contradiction

theorem inspect_denial {j : Job} {a : Names} {r : Row} (width : WidthThree j.1) (unique : j.2.Nodup)
    (hit : inspect a j = some (some r)) :
    r.eval a.contains = false ∧
      (∀ b,Extends j.1 j.2 b → r.eval b = true) ∧
      ∀ l ∈ r,l.1 ∈ j.2 := by
  simp only [inspect] at hit
  split at hit
  next => cases hit
  next =>
    obtain ⟨pins,chosen,same⟩ := Option.map_eq_some_iff.mp hit
    have distinct : ((readPins j.2 a.contains).map Prod.fst).Nodup := by
      simpa [readPins,List.map_map,Function.comp_def] using unique
    obtain ⟨sub,no⟩ := explanation_refutes width distinct chosen
    obtain rfl := (Option.some.inj same).symm
    refine ⟨Bool.eq_false_of_not_eq_true (fun yes =>
      (blocker_eval ..).mp yes (fun _ seen => read_fixes (sub.subset seen))),?_,fun _ used => blocker_supported sub.subset used⟩
    intro b extended
    apply (blocker_eval ..).mpr
    intro fits
    obtain ⟨w,model,agree⟩ := extended
    apply no
    refine ⟨w,?_,model⟩
    intro l used
    have named : l.1 ∈ j.2 := by
      obtain ⟨v,live,rfl⟩ := List.mem_map.mp (sub.subset used)
      exact live
    exact (agree l.1 named).trans (fits l used)

def catalogue (p : Config) : Rows := shortWords (signedNames p.2.2) 3

def admissible (names : Names) (r : Row) : Bool :=
  decide (r.length ≤ 3) && r.all (fun l => names.contains l.1)

theorem admitted {p : Config} {r : Row} : admissible p.2.2 r = true ↔ r ∈ catalogue p := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem,catalogue,mem_shortWords]
  refine and_congr_right' ⟨?_,?_⟩
  · intro h l used
    exact signedNames_mem.mpr (h l used)
  · intro h l used
    exact signedNames_mem.mp (h used)

def newRows (names : Names) (prior : Rows) (reports : List Report) : Rows :=
  (reports.filterMap Option.join).dedup.filter (fun r => admissible names r && !prior.contains r)

private theorem missing_iff {rs : Rows} {r : Row} :
    (!rs.contains r) = true ↔ r ∉ rs := by
  simp

theorem new_rows_spec {p : Config} {s : State} {reports : List Report} {r : Row} :
    r ∈ newRows p.2.2 s.1 reports ↔ some (some r) ∈ reports ∧ r ∈ catalogue p ∧ r ∉ s.1 := by
  simp only [newRows,List.mem_filter,List.mem_dedup,List.mem_filterMap,Bool.and_eq_true,
    missing_iff,admitted]
  constructor
  · rintro ⟨⟨result,used,good⟩,allowed,fresh⟩
    cases result with
    | none => cases good
    | some value =>
      cases value with
      | none => cases good
      | some row => obtain rfl := Option.some.inj good; exact ⟨used,allowed,fresh⟩
  · rintro ⟨used,allowed,fresh⟩
    exact ⟨⟨some (some r),used,rfl⟩,allowed,fresh⟩

def applyReports (names : Names) (acc : Rows) (reports : List Report) : State :=
  if reports.all (· == some none) then (acc,some true)
  else (acc ++ newRows names acc reports,none)

def advance (p : Config) (s : State) : State :=
  if s.2.isSome then s else
  match candidate (p.1 ++ s.1) with
  | none => s
  | some none => (s.1,some false)
  | some (some a) => applyReports p.2.2 s.1 (p.2.1.map (inspect a))

def start : State := ([],none)

def bound (p : Config) : Nat :=
  let n := 2 * p.2.2.length
  2 + n * (1 + n * (1 + n))

def tick (p : Config) (s : State × Bool) : State × Bool :=
  if s.2 then s else
    let next := advance p s.1
    (next,next == s.1)

def close (p : Config) : State := ((tick p)^[bound p] (start,false)).1

theorem tick_simulates (p : Config) (n : Nat) :
    let out := (tick p)^[n] (start,false)
    out.1 = (advance p)^[n] start ∧ (out.2 = true → advance p out.1 = out.1) := by
  induction n with
  | zero => exact ⟨rfl,fun bad => by cases bad⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    let prior := (tick p)^[n] (start,false)
    change (tick p prior).1 = advance p ((advance p)^[n] start) ∧
      ((tick p prior).2 = true → advance p (tick p prior).1 = (tick p prior).1)
    obtain ⟨agrees,fixed⟩ := ih
    by_cases stopped : prior.2 = true
    · have step : tick p prior = prior := by simp [tick,stopped]
      rw [step,← agrees]
      exact ⟨(fixed stopped).symm,fixed⟩
    · have step : tick p prior = (advance p prior.1,advance p prior.1 == prior.1) := by
        simp [tick,stopped]
      rw [step,← agrees]
      refine ⟨rfl,fun seen => ?_⟩
      have same := beq_iff_eq.mp seen
      simp only [same]

theorem close_eq_iterate (p : Config) : close p = (advance p)^[bound p] start :=
  (tick_simulates p (bound p)).1

theorem catalogue_bound (p : Config) : bound p = (catalogue p).length + 1 := by
  have twice (names : Names) : (signedNames names).length = 2*names.length := by
    induction names with
    | nil => rfl
    | cons n ns ih => simp [signedNames,List.length_flatMap,Nat.mul_add] at ih ⊢; omega
  simp only [bound,catalogue,length_shortWords_succ,twice]
  simp [shortWords]
  omega

def validState (p : Config) (s : State) : Prop := s.1.Nodup ∧ s.1 ⊆ catalogue p

theorem advance_valid {p : Config} {s : State} (valid : validState p s) :
    validState p (advance p s) := by
  simp only [advance]
  split
  · exact valid
  next _ =>
    split
    · exact valid
    · exact valid
    · simp only [applyReports]
      split
      · exact valid
      next _ =>
        refine ⟨List.nodup_append.mpr ⟨valid.1,(List.nodup_dedup _).filter _,?_⟩,?_⟩
        · intro a old b fresh eq
          exact (new_rows_spec.mp fresh).2.2 (eq ▸ old)
        · intro r hr
          exact (List.mem_append.mp hr).elim (fun old => valid.2 old) (fun new => (new_rows_spec.mp new).2.1)

theorem iterate_valid (p : Config) (n : Nat) : validState p ((advance p)^[n] start) := by
  induction n with
  | zero => exact ⟨List.nodup_nil,List.nil_subset _⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact advance_valid ih

def unused (p : Config) (s : State) : Rows := (catalogue p).filter (fun r => !s.1.contains r)

def measure (p : Config) (s : State) : Nat :=
  (unused p s).length + if s.2.isSome then 0 else 1

private theorem filter_sublist_of_imp {α : Type} {xs : List α} {cut keep : α → Bool}
    (isKept : ∀ x ∈ xs,cut x = true → keep x = true) :
    (xs.filter cut).Sublist (xs.filter keep) := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons x rest ih =>
    have tail := ih (fun y hy => isKept y (List.mem_cons_of_mem _ hy))
    cases a : cut x <;> cases b : keep x
    · simpa [a,b] using tail
    · simpa [a,b] using tail.cons x
    · have yes := isKept x List.mem_cons_self a
      simp [b] at yes
    · simpa [a,b] using tail.cons_cons x

private theorem unused_shortens {p : Config} {s : State} {rs : List Report}
    (gain : newRows p.2.2 s.1 rs ≠ []) :
    (unused p (s.1 ++ newRows p.2.2 s.1 rs,none)).length < (unused p s).length := by
  have sub : (unused p (s.1 ++ newRows p.2.2 s.1 rs,none)).Sublist (unused p s) := by
    apply filter_sublist_of_imp
    intro r _ absent
    exact missing_iff.mpr (fun old => (missing_iff.mp absent) (List.mem_append_left _ old))
  apply lt_of_le_of_ne sub.length_le
  intro eq
  have same := sub.eq_of_length eq
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ gain
  obtain ⟨_,scope,fresh⟩ := new_rows_spec.mp used
  have before : r ∈ unused p s := List.mem_filter.mpr ⟨scope,missing_iff.mpr fresh⟩
  have after : r ∈ unused p (s.1 ++ newRows p.2.2 s.1 rs,none) := same.symm ▸ before
  have off := (List.mem_filter.mp after).2
  have now : r ∈ s.1 ++ newRows p.2.2 s.1 rs := List.mem_append_right _ used
  exact (missing_iff.mp off) now

theorem advance_descends (p : Config) (s : State) :
    advance p s = s ∨ measure p (advance p s) < measure p s := by
  simp only [advance]
  split
  · exact .inl rfl
  next active =>
    obtain ⟨g,tag⟩ := s
    have running : tag = none := by cases tag <;> simp_all
    subst tag
    split
    · exact .inl rfl
    · exact .inr (by simp [measure,unused])
    next a _ =>
      simp only [applyReports]
      split
      · exact .inr (by simp [measure,unused])
      next _ =>
        by_cases gain : newRows p.2.2 g (p.2.1.map (inspect a)) = []
        · exact .inl (by simp [gain])
        · exact .inr (by simpa [measure] using unused_shortens (s := (g,none)) gain)

private theorem iterate_stops (p : Config) (n : Nat) (s : State) (enough : measure p s ≤ n) :
    advance p ((advance p)^[n] s) = (advance p)^[n] s := by
  induction n generalizing s with
  | zero =>
    rcases advance_descends p s with fixed | smaller
    · exact fixed
    · omega
  | succ n ih =>
    rcases advance_descends p s with fixed | smaller
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem close_fixed (p : Config) : advance p (close p) = close p := by
  rw [close_eq_iterate]
  apply iterate_stops
  simp [measure,unused,start,catalogue_bound]

#print axioms normalize_perm_eq
#print axioms blocker_eval
#print axioms inspect_denial
#print axioms new_rows_spec
#print axioms iterate_valid
#print axioms advance_descends
#print axioms tick_simulates
#print axioms close_fixed

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback
