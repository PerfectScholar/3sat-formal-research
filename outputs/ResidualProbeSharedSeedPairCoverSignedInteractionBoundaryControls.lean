import ResidualProbeSharedSeedPairCoverSignedInteractionBoundaryNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Boundary

open Cslib.Logic.PL

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

private def equalityPath : List Term :=
  [((0,1),(0,1,1,0)),((0,2),(0,1,1,0))]

private def priceAt (cap : Nat) (j : Job) : Term := summary cap j.2.1.1 j.1 j.2.2

theorem two_ports_retain_interaction :
    (offer 0 (prepare equalityPath (1,2)) 0).map (priceAt 0) = some ((1,2),(0,1,1,0)) := by
  decide +kernel

private def source : CNF Nat :=
  [[(1,true),(2,true),(3,true)],[(1,false),(2,false),(6,true)]]

theorem two_links_closed :
    Bridge.fromSAT 1 source = none ∧ first 1 source = some true ∧ fromSAT 1 source = some true := by
  have old : Bridge.fromSAT 1 source = none := by decide +kernel
  have one : first 1 source = some true := by decide +kernel
  exact ⟨old,one,by simp [fromSAT,one]⟩

private def clique (last : Nat) : List Term :=
  (pairs [0,1,2,3,4]).map fun e => (e,(0,0,0,if e = (3,4) then last else 1))

theorem one_entry_boundary :
    attempt 0 (clique 0,0) = some true ∧ attempt 0 (clique 1,0) = none := by
  constructor <;> decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Boundary
