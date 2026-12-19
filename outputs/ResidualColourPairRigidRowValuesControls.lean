import ResidualColourPairRigidRowValuesNative
import ResidualColourPairRigidContextControls

/-! Opposite decisions at the previous fixed point and a ternary dependence that cannot be dropped. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Equations)

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

private def corner (x y : Bool) : Choices := ([⟨[0],x⟩],[⟨[1],y⟩])

private def three : ChoicesList := [corner false false,corner false true,corner true false]
private def four : ChoicesList := corner true true :: three

theorem fixed_point_decisions :
    Contextual.solveBoard three = none ∧ solveBoard three = some true ∧
    Contextual.solveBoard four = none ∧ solveBoard four = some false := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

private def sharedValue : Choices := ([⟨[0],true⟩],[⟨[1,2,2],true⟩])
private def aliasBoard : ChoicesList := sharedValue :: three
private def aliasState : State := close aliasBoard

theorem binary_alias_is_essential :
    Contextual.solveBoard aliasBoard = none ∧ solveBoard aliasBoard = some false ∧
      (compile aliasState).2.Satisfiable := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  refine ⟨fun n => n == query (supports aliasState.2) [1,2,2],?_⟩
  decide +kernel

private def linked : Choices := ([⟨[0],true⟩],[⟨[0,1],true⟩])
private def trap : ChoicesList := linked :: three
private def trapState : State := close trap

theorem trap_unresolved :
    Contextual.solveBoard trap = none ∧ solveBoard trap = none := by
  constructor <;> decide +kernel

theorem isolated_clauses_accept : (compile trapState).2.Satisfiable := by
  let ss := supports trapState.2
  refine ⟨fun n => n == query ss [0,1],?_⟩
  decide +kernel

theorem joint_values_reject : ¬ ∃ a,Models trap a := by
  rintro ⟨a,model⟩
  have cut00 := model (corner false false) (by simp [trap,three])
  have cut01 := model (corner false true) (by simp [trap,three])
  have cut10 := model (corner true false) (by simp [trap,three])
  have cross := model linked List.mem_cons_self
  simp only [corner,linked,HoldsEither,AffineSystem.Holds,List.forall_mem_singleton,
    AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at cut00 cut01 cut10 cross
  cases x : a 0 <;> cases y : a 1 <;> simp_all
  cases cross

theorem joint_image_not_binary :
    ¬ ∃ g,PhaseJoin.AffineWidthTwo.Narrow g ∧
        PhaseJoin.AffineWidthTwo.Equivalent (image trapState) g := by
  have prior : Contextual.decideState trapState = none := trap_unresolved.1
  have failed : AffineBinaryAbsorption.solveBinary (compile trapState) = none := by
    have stop : solveState trapState = none := trap_unresolved.2
    simpa [solveState,prior] using stop
  intro proposed
  have ready := (binary_ready trapState).mpr proposed
  simp [failed] at ready

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves Contextual.Controls.cyclic_entry_regression.1,
    attempt_preserves Contextual.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Controls
