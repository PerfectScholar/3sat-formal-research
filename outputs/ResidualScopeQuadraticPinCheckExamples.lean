import ResidualScopeQuadraticPinCheck
import ResidualScopeQuadraticMomentsNative
import ResidualScopePairLiftCertificate

/-! A small signed source whose table pins remove the spurious unconditioned moment model. -/
namespace CanonicalResidual.NAE.QuadraticMoments.PinCheck

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table)

private def signed : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,true),(2,true)],
   [(0,true),(1,false),(2,true)],[(0,true),(1,true),(3,true)],
   [(0,false),(2,true),(3,true)]]

private def paired (rows : CNF Nat) : CNF Nat :=
  rows.flatMap fun r => [r,GlobalCut.opposite r]

def fixture : CNF Nat := paired signed

private def tables := ScopeConsistency.tables fixture

private def tableAt (i : Nat) : Table := tables[i]?.getD ([],[])

private def firstJoin := ScopePairLift.fuse (tableAt 0) (tableAt 1)

private def secondJoin := ScopePairLift.fuse (tableAt 0) (tableAt 2)

private theorem first_mem : firstJoin ∈ ScopePairLift.lift tables := by
  apply ScopePairLift.join_occurs (i := 0) (j := 1) <;> decide +kernel

private theorem second_mem : secondJoin ∈ ScopePairLift.lift tables := by
  apply ScopePairLift.join_occurs (i := 0) (j := 2) <;> decide +kernel

private theorem board_live : XORSAT.solve (prepare (SharedSelectors.compile fixture)).1 = true := by
  decide +kernel

theorem fixture_unconditioned_declines : QuadraticMoments.attempt fixture = none := by
  have yes : XORSAT.solve (equations (SharedSelectors.compile fixture)) = true := board_live
  simp [QuadraticMoments.attempt,QuadraticMoments.refutes,yes]

theorem fixture_join_has_candidates : firstJoin.2 ≠ [] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
theorem fixture_pins_all_blocked :
    ∀ w ∈ firstJoin.2, accepts (prepare (SharedSelectors.compile fixture)) (tagPins firstJoin.1 w) = false := by
  decide +kernel

theorem fixture_refuted : attempt fixture = some false := by
  have deadCheck : dead (prepare (SharedSelectors.compile fixture)) (ScopePairLift.lift tables) = true :=
    List.any_eq_true.mpr ⟨firstJoin,first_mem,
      List.all_eq_true.mpr (fun w used => by simp [fixture_pins_all_blocked w used])⟩
  have width : SharedSelectors.widthCheck fixture = true := by decide +kernel
  simp only [attempt,tryPrepared,width,ite_true,board_live,tables] at deadCheck ⊢
  rw [deadCheck]
  rfl

theorem fixture_preceding_feedback : ScopeAffineFeedback.attempt fixture = some false := by
  let subset := [firstJoin,secondJoin]
  have included : subset ⊆ ScopePairLift.lift tables := by
    intro t used
    simp only [subset,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact first_mem
    · exact second_mem
  have fails : ScopeConsistency.emptyTable ((ScopePairLift.pass^[1]) subset) = true := by decide +kernel
  have joint := ScopeAffineFeedback.rejects_overlap (ScopePairLift.sparse_rejects included fails)
  change ScopeAffineFeedback.reject (ScopeConsistency.tables fixture) = true at joint
  have width : SharedSelectors.widthCheck fixture = true := by decide +kernel
  simp only [ScopeAffineFeedback.attempt,width,ScopeAffineFeedback.rejectEarly_exact,joint,
    Bool.and_self,ite_true]

theorem fixture_deleted_sat : (paired (signed.drop 1)).Satisfiable :=
  ⟨fun v => v < 3,by decide +kernel⟩

end CanonicalResidual.NAE.QuadraticMoments.PinCheck
