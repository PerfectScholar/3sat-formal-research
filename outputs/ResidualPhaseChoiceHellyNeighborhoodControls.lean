import ResidualPhaseChoiceHellyNeighborhood

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.Neighborhood.Controls

open ChoicePair (Choice Relation Domain)
open BinaryAffine (Lit)
open Anchored (Data Triple)

set_option maxHeartbeats 8200000
set_option maxRecDepth 18000

private def lit (i : Nat) : Lit := (i,true)
private def offer (i : Nat) : Choice := (i,lit 0)

private def table (witnesses : List Lit) (pool : List Choice) (allows : Lit → Choice → Bool) : Relation :=
  witnesses.flatMap fun w => (pool.filter (allows w)).flatMap fun a => [((0,w),a),(a,(0,w))]

private def exterior (pool : List Choice) (edge : Choice → Choice → Bool) : Relation :=
  pool.flatMap fun a => (pool.filter (edge a)).map (a,·)

private def separated (cut : Bool) (a b : Choice) : Bool :=
  !(cut && ((a.1 == 4 && b.1 == 5) || (a.1 == 5 && b.1 == 4)))

private def fixture (cut : Bool) : Data :=
  let values := (List.range 7).map lit
  let pool := (List.range' 1 7).map offer
  let allows := fun (w : Lit) (a : Choice) => w.1 + 1 != a.1
  ((table values pool allows,(values,0)),(exterior pool (separated cut),pool))

private def anchors : Triple := (offer 1,offer 2,offer 3)
private def privateValues : Witnesses := (lit 0,lit 1,lit 2)

theorem four_incomparable_survivors_are_reached :
    Anchored.linked (fixture true).2.1 anchors = true ∧
      privateWitnesses (fixture true).1 anchors privateValues = true ∧
      (MaximalSupports.retained (narrow (fixture true) anchors privateValues)).length = 4 := by
  decide +kernel

theorem the_cut_helps_the_new_check_at_the_same_anchor_event :
    MaximalSupports.resolves (fixture true) anchors privateValues = false ∧
      resolves (fixture true) anchors privateValues = true ∧
      resolves (fixture false) anchors privateValues = false := by
  decide +kernel

theorem restoring_the_edge_yields_a_negative_local_verdict :
    inspect (narrow (fixture true) anchors privateValues) = some true ∧
      inspect (narrow (fixture false) anchors privateValues) = some false := by
  decide +kernel

private def cycle (broad : Bool) : Data :=
  let values := (List.range 4).map lit
  let pool := (List.range' 1 4).map offer
  let near := fun (a b : Choice) => a.1 % 4 + 1 == b.1 || b.1 % 4 + 1 == a.1
  let allows := fun (w : Lit) (a : Choice) =>
    if broad then (w.1 + 2) % 4 + 1 != a.1 else w.1 + 1 == a.1 || (w.1 + 1) % 4 + 1 == a.1
  ((table values pool allows,(values,0)),(exterior pool near,pool))

theorem common_support_can_peel_a_nonclique_neighborhood :
    clique (cycle true).2.1 (neighbors (cycle true) (offer 1)) = false ∧
      review (cycle true) (offer 1) = some true ∧ inspect (cycle true) = some true := by
  decide +kernel

theorem edge_supports_leave_the_same_cycle_undecided :
    (MaximalSupports.retained (cycle false)).length = 4 ∧
      inspect (MaximalSupports.compress (cycle false)) = none := by
  decide +kernel

theorem every_coherent_selection_of_the_undecided_cycle_lifts : AllCoherent (cycle false) := by
  classical
  intro q live fit
  have block13 : coherent (cycle false).2.1 (offer 1) (offer 3) = false := by decide +kernel
  have block24 : coherent (cycle false).2.1 (offer 2) (offer 4) = false := by decide +kernel
  have not3 (one : offer 1 ∈ q) (three : offer 3 ∈ q) : False :=
    Bool.false_ne_true (block13.symm.trans (fit _ one _ three))
  have not4 (two : offer 2 ∈ q) (four : offer 4 ∈ q) : False :=
    Bool.false_ne_true (block24.symm.trans (fit _ two _ four))
  have who (a : Choice) (h : a ∈ q) : a = offer 1 ∨ a = offer 2 ∨ a = offer 3 ∨ a = offer 4 := by
    have member : a ∈ [offer 1,offer 2,offer 3,offer 4] := live a h
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  by_cases first : offer 1 ∈ q <;> by_cases second : offer 2 ∈ q
  · refine ⟨lit 0,by decide +kernel,fun a ha => ?_⟩
    rcases who a ha with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact (not3 first ha).elim
    · exact (not4 second ha).elim
  · refine ⟨lit 3,by decide +kernel,fun a ha => ?_⟩
    rcases who a ha with rfl | rfl | rfl | rfl
    · decide +kernel
    · exact (second ha).elim
    · exact (not3 first ha).elim
    · decide +kernel
  · refine ⟨lit 1,by decide +kernel,fun a ha => ?_⟩
    rcases who a ha with rfl | rfl | rfl | rfl
    · exact (first ha).elim
    · decide +kernel
    · decide +kernel
    · exact (not4 second ha).elim
  · refine ⟨lit 2,by decide +kernel,fun a ha => ?_⟩
    rcases who a ha with rfl | rfl | rfl | rfl
    · exact (first ha).elim
    · exact (second ha).elim
    · decide +kernel
    · decide +kernel

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.Neighborhood.Controls
