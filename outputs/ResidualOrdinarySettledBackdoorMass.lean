import ResidualOrdinarySettledBackdoor
import ResidualOrdinaryBalancedPairBackdoorMass

namespace CanonicalResidual.OrdinarySettledBackdoor

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence (Formula)
open OrdinaryBalancedBackdoor (Packet size separate part_positive side_mass)
open OrdinaryBalancedPairBackdoor
  (Plan planBoards pairBoards share share_members share_mass mass budget root_mass rootBudget planCode plan_mass_of_halves)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections (sectionCode boards)
open ParityElimination.WidthTwo.IsolatedTriangles (settleSource)

set_option maxRecDepth 23000
set_option maxHeartbeats 9500000

private theorem settled_mass (f : Formula) : ((boards (settledSection f)).map size).sum ≤ f.distinctVars.length :=
  (side_mass (settleSource f)).trans (settled_count f)

theorem initial_mass (f : Formula) : mass (sectionCode (settledSection f)) ≤ rootBudget f := by
  apply (root_mass (settleSource f)).trans
  have cap := settled_count f
  exact Nat.mul_le_mul_left 20 (max_le_max le_rfl (Nat.mul_le_mul (Nat.mul_le_mul cap cap) cap))

private theorem first_shrinks {p : Packet} {u : Nat} (live : u ∈ p.2.distinctVars) (a : Bool) :
    (p.2.restrict u a).distinctVars.length ≤ size p-1 := by
  have strict := CNF.numVars_restrict_lt (b := a) (CNF.mem_distinctVars.mp live)
  change (p.2.restrict u a).distinctVars.length ≤ p.2.distinctVars.length - 1
  rw [CNF.length_distinctVars,CNF.length_distinctVars]
  omega

private theorem second_shrinks {p : Packet} {u : Nat} (live : u ∈ p.2.distinctVars) (v : Nat) (a b : Bool) :
    ((p.2.restrict u a).restrict v b).distinctVars.length ≤ size p-1 := by
  apply Nat.le_trans _ (first_shrinks live a)
  rw [CNF.length_distinctVars,CNF.length_distinctVars]
  exact CNF.numVars_restrict_le ..

private theorem plan_bounds {p : Packet} {plan : Plan} (picked : choosePlan p = some plan) :
    0 < size p ∧ (∀ b ∈ planBoards plan,0 < size b ∧ size b ≤ size p/2) ∧
      ((planBoards plan).map size).sum ≤ 4*(size p-1) := by
  rcases choose_cases picked with ⟨v,hit,rfl⟩ | ⟨ends,hit,rfl⟩
  · obtain ⟨live,half⟩ := chooseOne_spec hit
    refine ⟨List.length_pos_of_mem live,?_,?_⟩
    · intro b hb
      rcases share_members hb with ha | ha
      · have bound := half b hb
        exact ⟨part_positive ha,by omega⟩
      · have bound := half b hb
        exact ⟨part_positive ha,by omega⟩
    · have left := (settled_mass (p.2.restrict v false)).trans (first_shrinks live false)
      have right := (settled_mass (p.2.restrict v true)).trans (first_shrinks live true)
      have shared := share_mass (firstSide p v false) (firstSide p v true)
      change ((pairBoards (share (firstSide p v false) (firstSide p v true))).map size).sum ≤ _
      exact shared.trans (by unfold firstSide; omega)
  · obtain ⟨live,_,_,half⟩ := choosePair_spec hit
    have pos (a : Bool) {b : Packet} (h : b ∈ pairBoards (pairAt p ends.1 ends.2 a)) : 0 < size b :=
      (share_members h).elim part_positive part_positive
    refine ⟨List.length_pos_of_mem live,?_,?_⟩
    · intro b hb
      have bound := half b hb
      exact ⟨(List.mem_append.mp hb).elim (pos false) (pos true),by omega⟩
    · have one (a t : Bool) := (settled_mass ((p.2.restrict ends.1 a).restrict ends.2 t)).trans
          (second_shrinks live ends.2 a t)
      have cap (a : Bool) : ((pairBoards (pairAt p ends.1 ends.2 a)).map size).sum ≤ 2*(size p-1) := by
        have left := one a false
        have right := one a true
        apply (share_mass (secondSide p ends.1 ends.2 a false) (secondSide p ends.1 ends.2 a true)).trans
        unfold secondSide
        omega
      simp only [twoPlan,planBoards,List.map_append,List.sum_append]
      have left := cap false
      have right := cap true
      omega


theorem chosen_mass {p : Packet} {plan : Plan} (picked : choosePlan p = some plan) :
    mass (planCode plan) ≤ budget p := by
  obtain ⟨pos,inside,total⟩ := plan_bounds picked
  exact plan_mass_of_halves pos inside total

#print axioms initial_mass
#print axioms chosen_mass

end CanonicalResidual.OrdinarySettledBackdoor
