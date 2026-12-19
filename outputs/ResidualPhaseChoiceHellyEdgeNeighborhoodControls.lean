import ResidualPhaseChoiceHellyEdgeNeighborhood

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.EdgeNeighborhood.Controls

open ChoicePair (Choice Relation)
open BinaryAffine (Lit)
open Anchored (Data Triple supports)

set_option maxHeartbeats 9500000
set_option maxRecDepth 19000

private def value (i : Nat) : Lit := (i,true)
private def offer (i : Nat) : Choice := (i,value 0)

private def table (ws : List Lit) (pool : List Choice) (allows : Lit → Choice → Bool) : Relation :=
  ws.flatMap fun w => (pool.filter (allows w)).flatMap fun a => [((0,w),a),(a,(0,w))]

private def relation (pool : List Choice) (edge : Choice → Choice → Bool) : Relation :=
  pool.flatMap fun a => (pool.filter (edge a)).map (a,·)

private def cycleEdge (a b : Choice) : Bool :=
  (a.1 - 4 + 1) % 4 + 4 == b.1 || (b.1 - 4 + 1) % 4 + 4 == a.1

private def cycle (diagonal : Bool) : Data :=
  let ws := (List.range 7).map value
  let pool := (List.range' 1 7).map offer
  let allows := fun (w : Lit) (a : Choice) =>
    if a.1 ≤ 3 then w.1 + 1 != a.1 else if w.1 < 3 then true
    else w.1 + 1 == a.1 || (w.1 - 3 + 1) % 4 + 4 == a.1
  let adjacent := fun (a b : Choice) =>
    decide (a.1 ≤ 3) || decide (b.1 ≤ 3) || cycleEdge a b ||
      (diagonal && ((a.1 == 4 && b.1 == 6) || (a.1 == 6 && b.1 == 4)))
  ((table ws pool allows,(ws,0)),(relation pool adjacent,pool))

private def anchors : Triple := (offer 1,offer 2,offer 3)
private def seeds : Witnesses := (value 0,value 1,value 2)
private def after (diagonal : Bool) : Data := MaximalSupports.compress (narrow (cycle diagonal) anchors seeds)

theorem four_cycle_reaches_the_edge_check_from_the_same_anchor_event :
    Anchored.linked (cycle false).2.1 anchors = true ∧
      privateWitnesses (cycle false).1 anchors seeds = true ∧
      (after false).1.2.1.length = 4 ∧ Neighborhood.inspect (after false) = none ∧
      resolves (cycle false) anchors seeds = true := by
  decide +kernel

theorem adding_one_diagonal_certifies_a_genuine_local_obstruction :
    inspect (after false) = some true ∧ inspect (after true) = some false ∧
      resolves (cycle true) anchors seeds = false := by
  decide +kernel

private def part (a : Choice) : Nat := (a.1-1)/2
private def side (a : Choice) : Nat := (a.1-1)%2

private def tripartite : Data :=
  let ws := (List.range 8).map value
  let pool := (List.range' 1 6).map offer
  let allows := fun (w : Lit) (a : Choice) => (w.1 / (2 ^ part a)) % 2 == side a
  ((table ws pool allows,(ws,0)),(relation pool (fun a b => part a != part b),pool))

private def chooseValue (x y z : Bool) : Lit := value (x.toNat + 2*y.toNat + 4*z.toNat)

private def chosen (x y z : Bool) (a : Choice) : Bool :=
  if a.1 == 1 then !x else if a.1 == 2 then x else if a.1 == 3 then !y else
    if a.1 == 4 then y else if a.1 == 5 then !z else z

private theorem choice_supports (x y z : Bool) :
    chooseValue x y z ∈ tripartite.1.2.1 ∧
      (tripartite.2.2.all fun a => !chosen x y z a || supports tripartite.1 (chooseValue x y z) a) = true := by
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem every_coherent_selection_of_the_tripartite_case_lifts : AllCoherent tripartite := by
  intro q live fit
  let x := q.contains (offer 2)
  let y := q.contains (offer 4)
  let z := q.contains (offer 6)
  obtain ⟨hw,valid⟩ := choice_supports x y z
  have notTogether {a b : Choice} (off : coherent tripartite.2.1 a b = false) (one : a ∈ q) : q.contains b = false :=
    Bool.eq_false_iff.mpr (fun hit => Bool.false_ne_true (off.symm.trans (fit a one b (List.contains_iff_mem.mp hit))))
  refine ⟨chooseValue x y z,hw,fun a ha => ?_⟩
  have known : a ∈ [offer 1,offer 2,offer 3,offer 4,offer 5,offer 6] := live a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  have selected : chosen x y z a = true := by
    rcases known with rfl | rfl | rfl | rfl | rfl | rfl
    · have nx := notTogether (b := offer 2) (by decide +kernel) ha
      change Bool.not (q.contains (offer 2)) = true
      exact congrArg Bool.not nx
    · change q.contains (offer 2) = true
      exact List.contains_iff_mem.mpr ha
    · have ny := notTogether (b := offer 4) (by decide +kernel) ha
      change Bool.not (q.contains (offer 4)) = true
      exact congrArg Bool.not ny
    · change q.contains (offer 4) = true
      exact List.contains_iff_mem.mpr ha
    · have nz := notTogether (b := offer 6) (by decide +kernel) ha
      change Bool.not (q.contains (offer 6)) = true
      exact congrArg Bool.not nz
    · change q.contains (offer 6) = true
      exact List.contains_iff_mem.mpr ha
  simpa [selected] using List.all_eq_true.mp valid a (live a ha)

theorem the_tripartite_case_still_stalls_after_compression :
    (MaximalSupports.retained tripartite).length = 8 ∧
      inspectWide (MaximalSupports.compress tripartite) = none := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.EdgeNeighborhood.Controls
