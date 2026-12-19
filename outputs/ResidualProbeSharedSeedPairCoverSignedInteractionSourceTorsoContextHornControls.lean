import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextHornNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Horn

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock.Orientation
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

private def triangle : CNF Nat := [[(0,true),(1,true),(2,true)]]

private def scaffold (last : Bool) : CNF Nat :=
  [[(0,false),(1,false)],[(1,false),(2,false)],[(0,false),(3,true)],[(2,false),(3,last)]]

def fixture (last : Bool) : CNF Nat := triangle ++ scaffold last

theorem same_supports_one_sign :
    (fixture true).map (List.map Prod.fst) = (fixture false).map (List.map Prod.fst) := rfl

theorem both_cases_sat (last : Bool) : (fixture last).Satisfiable :=
  ⟨fun v => v == 1,by cases last <;> decide +kernel⟩

theorem binary_rejects_both : Context.attempt 8 (fixture true) = none ∧ Context.attempt 8 (fixture false) = none := by
  decide +kernel

theorem one_sign_changes_common_orientation :
    attempt 8 (fixture true) = some true ∧ attempt 8 (fixture false) = none := by
  decide +kernel

theorem negative_case_reaches_orientation :
    ∃ g, compile 8 (fixture false) = some g ∧ ¬ Renamable g := by
  have received : (compile 8 (fixture false)).isSome = true := by decide +kernel
  cases got : compile 8 (fixture false) with
  | none => simp [got] at received
  | some g =>
    refine ⟨g,rfl,?_⟩
    intro yes
    have check := (solve_checks g).mpr yes
    have decided : attempt 8 (fixture false) =
        some (HornSAT.solve (PhaseJoin.Cofactor.HornBlock.Orientation.oriented g)) := by
      simp [attempt,got,decideHorn,check]
    simp [one_sign_changes_common_orientation.2] at decided

private def rows : Phases :=
  ((([false,true] : List Bool).flatMap fun a => ([false,true] : List Bool).flatMap fun b =>
    ([false,true] : List Bool).map fun c => [(0,a),(1,b),(2,c)]))

private def positive : Phases := rows.filter fun pins => pins.contains (0,true)

private def raw : CNF Nat := (rows.filter fun pins => !positive.contains pins).map deny

theorem trimming_exposes_orientation :
    TwoSAT.solve (checks raw) = false ∧
      TwoSAT.solve (checks (summarize rows positive)) = true ∧
      summarize rows positive = [[(0,true)],[(0,true)],[(0,true)],[(0,true)]] := by
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Horn
