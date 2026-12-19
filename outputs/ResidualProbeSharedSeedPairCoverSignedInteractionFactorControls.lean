import ResidualProbeSharedSeedPairCoverSignedInteractionFactorNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Factor

open TwoPortPrices (atMask Prices)
open Cslib.Logic.PL Cslib.Complexity

private def ring (x y z : Nat) : List Term :=
  [((x,y),(0,0,0,1)),((y,z),(0,0,0,1)),((x,z),(0,0,0,1)),
   ((x,x),(1,0,0,0)),((y,y),(1,0,0,0)),((z,z),(1,0,0,0))]

private def bridge (last : Nat) : List Term :=
  [((2,3),(0,0,0,1)),((3,2),(1,1,1,last))]

private def fixture (last : Nat) : List Term :=
  ring 0 1 2 ++ ring 3 4 5 ++ bridge last

set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

theorem cancelled_bridge_structure :
    (preparedBlocks (fixture 0)).length = 2 ∧
      (preparedBlocks (fixture 0)).all (fun p => (Pins.locate 1 p).isSome) = true ∧
      Pins.locate 1 (merge (fixture 0)) = none := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem nonzero_bridge_structure :
    (preparedBlocks (fixture 1)).length = 1 ∧
      (preparedBlocks (fixture 1)).all (fun p => (Pins.locate 1 p).isNone) = true := by
  constructor <;> decide +kernel

private theorem ring_bound (x y z : Nat) (a : Assignment) : 2 ≤ score (ring x y z) a := by
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [score,ring,atMask,Prices.empty,Prices.left,Prices.right,Prices.both,hx,hy,hz]

private theorem bridge_constant (a : Assignment) : score (bridge 0) a = 1 := by
  cases hx : a 2 <;> cases hy : a 3 <;>
    simp [score,bridge,atMask,Prices.empty,Prices.left,Prices.right,Prices.both,hx,hy]

theorem cancelled_bridge_threshold :
    solve 1 (fixture 0,4) = some false ∧ solve 1 (fixture 0,5) = some true := by
  have located : ∀ p ∈ preparedBlocks (fixture 0), (Pins.locate 1 p).isSome = true :=
    List.all_eq_true.mp cancelled_bridge_structure.2.1
  obtain ⟨b,below⟩ := solve_total_of_located 1 (fixture 0,4) located
  obtain ⟨c,atMinimum⟩ := solve_total_of_located 1 (fixture 0,5) located
  have small : ¬ within (fixture 0) 4 := by
    rintro ⟨a,bound⟩
    have left := ring_bound 0 1 2 a
    have right := ring_bound 3 4 5 a
    simp only [fixture,score_append,bridge_constant] at bound
    omega
  have feasible : within (fixture 0) 5 := ⟨fun v => v == 2 || v == 5,by decide +kernel⟩
  have no : b = false := Bool.eq_false_iff.mpr fun wrong => small ((solve_exact below).mp wrong)
  have yes : c = true := (solve_exact atMinimum).mpr feasible
  exact ⟨below.trans (congrArg some no),atMinimum.trans (congrArg some yes)⟩

theorem nonzero_bridge_declines : solve 1 (fixture 1,5) = none := by
  decide +kernel

private def sharedLiteral (sign : Bool) : CNF Nat :=
  [[(1,true),(2,true),(3,true)],[(1,sign),(5,true),(6,true)]]

private def sourceInstance (sign : Bool) : VertexCoverInstance :=
  IndependentSet.toVertexCover (SAT.toIndependentSet (sharedLiteral sign))

private def sourceRows (sign : Bool) : List Term :=
  Pins.coverRows (DoubleCover.Tie.FixedPoint.clean (sourceInstance sign).graph)

theorem binary_cnf_shared_literal :
    Pins.fromSAT 1 (sharedLiteral true) = none ∧
      fromSAT 1 (sharedLiteral true) = some true ∧
      fromSAT 1 (sharedLiteral false) = none ∧ (sharedLiteral false).Satisfiable := by
  refine ⟨?_,?_,?_,?_⟩
  · decide +kernel
  · have located : ∀ p ∈ preparedBlocks (sourceRows true), (Pins.locate 1 p).isSome = true := by
      apply List.all_eq_true.mp
      decide +kernel
    obtain ⟨b,answer⟩ := solve_total_of_located 1 (sourceRows true,(sourceInstance true).k) located
    have size : (sourceInstance true).k ≤ (sourceInstance true).graph.vertices.toFinset.card := by
      decide +kernel
    have hit : fromSAT 1 (sharedLiteral true) = some b := by
      change atSource 1 (sourceInstance true) = some b
      rw [atSource,ite_eq_left size]
      change (solve 1 (sourceRows true,(sourceInstance true).k)).orElse _ = _
      simp [answer]
    have sat : (sharedLiteral true).Satisfiable := ⟨fun _ => true,by decide +kernel⟩
    exact hit.trans (congrArg some ((from_sat_exact hit).mpr sat))
  · decide +kernel
  · exact ⟨fun _ => true,by decide +kernel⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Factor
