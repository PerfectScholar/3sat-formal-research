import ResidualAffineCoverEnvelopeSolve
import ResidualAffineCoverLeafControls

namespace CanonicalResidual.PhaseJoin.AffineCoverEnvelope

open AffineRows (Equations)
open AffineCoverLeaf (Query)

private abbrev familyEncode := CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode

set_option maxRecDepth 19000
set_option maxHeartbeats 14500000

def splitQuery : Query := ([],familyEncode AffineCoverLeaf.splitCNF)

theorem split_family_now_has_exact_coverage :
    AffineCoverLeaf.runCNF AffineCoverLeaf.splitCNF = none ∧
      (compress splitQuery).map (fun b => decide (32 * volume [] b = 7 * 2^(budget b))) = some true ∧
      runCNF AffineCoverLeaf.splitCNF = some true := by
  exact ⟨AffineCoverLeaf.three_way_path_families_split.2.2.2.2,by decide +kernel,by decide +kernel⟩

def parityPin (b : Bool) : Equations := [⟨[1,2],b⟩,⟨[3],false⟩]

def threeDenials (b : Bool) : Query := ([],[[⟨[1],false⟩],[⟨[2],false⟩],parityPin b])

theorem two_equation_denial_can_be_absorbed_jointly :
    AffineCoverLeaf.pairwiseNoncontained (threeDenials true) = true ∧
      blockNeg (envelope (threeDenials true)) (parityPin true) = [] ∧
      (compress (threeDenials true)).isSome = true ∧
      blockNeg (envelope (threeDenials false)) (parityPin false) = [] ∧
      compress (threeDenials false) = none := by
  decide +kernel

def shared : Equations := [⟨[5,6],false⟩,⟨[6],true⟩]

def coveredPrefix (b : Bool) : Query :=
  (shared,[⟨[7],false⟩,⟨[7],b⟩].map fun e => e :: shared)

theorem a_changed_residual_parity_changes_the_exact_answer :
    (compress (coveredPrefix true)).isSome = true ∧ (compress (coveredPrefix false)).isSome = true ∧
      run (coveredPrefix true) = some false ∧ run (coveredPrefix false) = some true := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineCoverEnvelope

