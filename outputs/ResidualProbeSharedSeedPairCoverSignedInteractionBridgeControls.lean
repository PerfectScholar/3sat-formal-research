import ResidualProbeSharedSeedPairCoverSignedInteractionBridgeNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Bridge

open Cslib.Logic.PL
open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

private def simpleLink : Term := ((0,1),(1,2,3,5))

theorem boundary_values_distinct :
    step 0 [simpleLink,unary 0 0 0] = [unary 1 1 3] := by
  decide +kernel

private def ring (x y z : Nat) : List Term :=
  [((x,y),(0,0,0,1)),((y,z),(0,0,0,1)),((x,z),(0,0,0,1)),
   unary x 1 0,unary y 1 0,unary z 1 0]

private def chain : List Term :=
  ring 0 1 2 ++ ring 3 4 5 ++ ring 6 7 8 ++ [((2,3),(0,0,0,1)),((5,6),(0,0,0,1))]

theorem repeated_absorption :
    couplingCount chain = 11 ∧ couplingCount (step 1 chain) = 7 ∧
      couplingCount ((step 1)^[2] chain) = 3 ∧ couplingCount (run 1 chain) = 3 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

private def sharedClauses (second : Bool) : CNF Nat :=
  [[(1,true),(2,true),(3,true)],[(1,false),(2,second),(6,true)]]

theorem one_link_source :
    Factor.fromSAT 1 (sharedClauses true) = none ∧ fromSAT 1 (sharedClauses true) = some true := by
  constructor <;> decide +kernel

theorem two_links_source :
    fromSAT 1 (sharedClauses false) = none ∧ (sharedClauses false).Satisfiable := by
  exact ⟨by decide +kernel,⟨fun _ => true,by decide +kernel⟩⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Bridge
