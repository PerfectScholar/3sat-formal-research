import ResidualResolution
import CanonicalResidualSearch
import Mathlib.Data.Finset.Sort

/-! Use exact projection when it keeps width and clause count bounded. -/
namespace CanonicalResidual

open Cslib Cslib.Complexity Cslib.Logic.PL Finset AmortizedBitSearch SharedResidualSearch

def Admissible (f : Key) (v : Nat) : Prop :=
  (eliminate f v).card ≤ f.card ∧ ∀ r ∈ eliminate f v, r.card ≤ 3

instance (f : Key) (v : Nat) : Decidable (Admissible f v) := by
  unfold Admissible
  infer_instance

def pickEliminate (f : Key) : Option Nat :=
  if (∅ : Row) ∈ f then none
  else ((vars f).sort (· ≤ ·)).find? (fun v => decide (Admissible f v))

theorem pickEliminate_spec {f : Key} {v : Nat} (picked : pickEliminate f = some v) :
    v ∈ vars f ∧ Admissible f v := by
  unfold pickEliminate at picked
  split at picked
  · contradiction
  · have yes := List.find?_some (p := fun w => decide (Admissible f w)) picked
    exact ⟨(Finset.mem_sort _).mp (List.mem_of_find?_eq_some picked), of_decide_eq_true yes⟩

theorem pickEliminate_none {f : Key} (blocked : ∀ v ∈ vars f, ¬ Admissible f v) :
    pickEliminate f = none := by
  unfold pickEliminate
  split
  · rfl
  · apply List.find?_eq_none.mpr
    intro v present
    exact fun okay => blocked v ((Finset.mem_sort _).mp present) (of_decide_eq_true okay)

theorem pickEliminate_min {f : Key} {v : Nat} (live : (∅ : Row) ∉ f)
    (used : v ∈ vars f) (okay : Admissible f v)
    (earlier : ∀ w ∈ vars f, w < v → ¬ Admissible f w) : pickEliminate f = some v := by
  unfold pickEliminate
  rw [ite_eq_right live]
  let xs := (vars f).sort (· ≤ ·)
  have present : v ∈ xs := (Finset.mem_sort _).mpr used
  obtain ⟨pre, post, shape⟩ := List.mem_iff_append.mp present
  have sorted : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have different : xs.Pairwise (· ≠ ·) := Finset.sort_nodup _ _
  rw [shape, List.pairwise_append] at sorted different
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨decide_eq_true okay, pre, post, shape, ?_⟩
  intro w before
  have less := lt_of_le_of_ne (sorted.2.2 w before v (List.mem_cons_self ..))
    (different.2.2 w before v (List.mem_cons_self ..))
  have member : w ∈ xs := shape.symm ▸ List.mem_append_left _ before
  have no := earlier w ((Finset.mem_sort _).mp member) less
  simp [no]

def eliminateOnly : Nat → Key → Key
  | 0, f => f
  | fuel + 1, f =>
    match pickEliminate f with
    | none => f
    | some v => eliminateOnly fuel (eliminate f v)

theorem eliminateOnly_sat (fuel : Nat) (f : Key) : Sat (eliminateOnly fuel f) ↔ Sat f := by
  induction fuel generalizing f with
  | zero => rfl
  | succ fuel ih =>
    cases chosen : pickEliminate f with
    | none => simp only [eliminateOnly, chosen]
    | some v => exact
        (show Sat (eliminateOnly (fuel+1) f) ↔ Sat (eliminate f v) by
          simpa only [eliminateOnly, chosen] using ih (eliminate f v)).trans (sat_eliminate f v)

theorem eliminateOnly_card (fuel : Nat) (f : Key) : (eliminateOnly fuel f).card ≤ f.card := by
  induction fuel generalizing f with
  | zero => exact le_rfl
  | succ fuel ih =>
    cases chosen : pickEliminate f with
    | none => simp [eliminateOnly, chosen]
    | some v =>
      simpa only [eliminateOnly, chosen] using
        (ih (eliminate f v)).trans (pickEliminate_spec chosen).2.1

theorem eliminateOnly_fixed (fuel : Nat) (f : Key) (enough : (vars f).card ≤ fuel) :
    pickEliminate (eliminateOnly fuel f) = none := by
  induction fuel generalizing f with
  | zero =>
    cases chosen : pickEliminate f with
    | none => exact chosen
    | some v =>
      have positive := Finset.card_pos.mpr ⟨v, (pickEliminate_spec chosen).1⟩
      omega
  | succ fuel ih =>
    cases chosen : pickEliminate f with
    | none => simp only [eliminateOnly, chosen]
    | some v =>
      have smaller := vars_eliminate_lt (pickEliminate_spec chosen).1
      simpa only [eliminateOnly, chosen] using ih (eliminate f v) (by omega)

def saturateElimination (f : Key) : Key := eliminateOnly (vars f).card f

theorem saturateElimination_fixed (f : Key) : pickEliminate (saturateElimination f) = none :=
  eliminateOnly_fixed _ f le_rfl

def eliminationStep (f : Key) : Action Key :=
  match pickEliminate f with
  | none => step f
  | some v => .branch [eliminate f v]

theorem eliminationStep_certificate : Certificate eliminationStep Sat (fun k => (vars k).card) := by
  constructor
  · intro f answer h
    cases pick : pickEliminate f with
    | none => exact step_certificate.answer (by simpa [eliminationStep, pick] using h)
    | some v => simp [eliminationStep, pick] at h
  · intro f children child h used sat
    cases pick : pickEliminate f with
    | none =>
      exact step_certificate.soundEdge (by simpa [eliminationStep, pick] using h) used sat
    | some v =>
      have same : [eliminate f v] = children := by simpa [eliminationStep, pick] using h
      subst children
      obtain rfl := List.mem_singleton.mp used
      exact (sat_eliminate _ _).mp sat
  · intro f children h sat
    cases pick : pickEliminate f with
    | none => exact step_certificate.witnessProgress (by simpa [eliminationStep, pick] using h) sat
    | some v =>
      have same : [eliminate f v] = children := by simpa [eliminationStep, pick] using h
      subst children
      exact ⟨eliminate f v, by simp, (sat_eliminate _ _).mpr sat,
        vars_eliminate_lt (pickEliminate_spec pick).1⟩

theorem eliminationStep_decreases (f k : Key) (used : k ∈ (eliminationStep f).children) :
    (vars k).card < (vars f).card := by
  cases pick : pickEliminate f with
  | none => exact step_decreases f k (by simpa [eliminationStep, pick] using used)
  | some v =>
    have same : k = eliminate f v := by simpa [eliminationStep, pick, Action.children] using used
    subst k
    exact vars_eliminate_lt (pickEliminate_spec pick).1

theorem eliminationStep_binary (f : Key) : (eliminationStep f).children.length ≤ 2 := by
  cases chosen : pickEliminate f with
  | none => simpa only [eliminationStep, chosen] using step_binary f
  | some v => simp [eliminationStep, chosen, Action.children]

def solveWithElimination (f : Key) : Bool :=
  (explore eliminationStep (2 ^ ((vars f).card + 1)) [] [f]).getD false

theorem solveWithElimination_correct (f : Key) : solveWithElimination f = true ↔ Sat f := by
  obtain ⟨result, ran, yes⟩ := solveWithBinaryRank eliminationStep_certificate
    eliminationStep_decreases eliminationStep_binary f
  unfold solveWithElimination
  rw [ran]
  exact yes

def decideThreeSATWithElimination (f : CNF Nat) : Bool :=
  (f.all fun c => decide (c.length ≤ 3)) && solveWithElimination (encode f)

theorem decideThreeSATWithElimination_correct (f : CNF Nat) :
    decideThreeSATWithElimination f = true ↔ f ∈ ThreeSAT := by
  change decideThreeSATWithElimination f = true ↔ (∀ c ∈ f, c.length ≤ 3) ∧ f.Satisfiable
  simp [decideThreeSATWithElimination, Bool.and_eq_true, List.all_eq_true,
    solveWithElimination_correct, sat_encode]

end CanonicalResidual

#print axioms CanonicalResidual.eliminationStep_certificate
#print axioms CanonicalResidual.eliminateOnly_sat
#print axioms CanonicalResidual.saturateElimination_fixed
#print axioms CanonicalResidual.decideThreeSATWithElimination_correct
