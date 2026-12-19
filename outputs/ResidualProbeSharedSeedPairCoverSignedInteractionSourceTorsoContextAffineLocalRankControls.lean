import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankCoverage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 22000
set_option maxHeartbeats 6200000

private def parity : XORSAT.System := [⟨[0,1,2],true⟩]

private def attached : CNF Nat :=
  [[(0,false),(2,false)],[(1,false),(2,false)],[(0,true),(3,true)],[(1,true),(3,true)]]

private def closed : Mixed := (parity,attached)

def opened : Mixed := (parity,attached ++ [[(2,true),(3,true)]])

private theorem both_satisfiable : Satisfiable closed ∧ Satisfiable opened := by
  let a (v : Nat) := v == 2 || v == 3
  refine ⟨⟨a,?_,by decide +kernel⟩,⟨a,?_,by decide +kernel⟩⟩ <;>
    (intro e he; have eq : e = (⟨[0,1,2],true⟩ : AffineEquation Nat) := by simpa [closed,opened,parity] using he
     subst e
     decide +kernel)

theorem opening_third_port_changes_domain :
    (boundary (layout closed).2.distinctVars [0,1,2]).length = 2 ∧
    (boundary (layout opened).2.distinctVars [0,1,2]).length = 3 := by
  decide +kernel

theorem opening_third_port_declines_despite_satisfiability :
    attempt 1 8 closed = some true ∧ attempt 1 8 opened = none ∧ Satisfiable opened := by
  have thin : ProjectedPins.Binary closed.2 := by
    intro r hr
    have all : closed.2.all (fun c => decide (c.length ≤ 2)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all r hr)
  have fit : (layout closed).1.all (fun b => decide ((piece closed b).1.length ≤ 1)) = true := by decide +kernel
  have small : (layout closed).1.all (fun b => decide ((boundary (layout closed).2.distinctVars b).length ≤ 2)) = true := by
    decide +kernel
  obtain ⟨reply,got⟩ := attempt_of_two_ports (k := 1) (cap := 8) thin (by decide)
    (fun b hb => of_decide_eq_true (List.all_eq_true.mp fit b hb))
    (fun b hb => of_decide_eq_true (List.all_eq_true.mp small b hb))
  exact ⟨got.trans (congrArg some ((attempt_exact got).mpr both_satisfiable.1)),
    by decide +kernel,both_satisfiable.2⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
