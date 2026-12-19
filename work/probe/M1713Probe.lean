import ResidualWidePairFeedbackGuardedRelay

namespace CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback.BinaryChains.SharedGuardRelay

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open CachedDenials (viable)
open ConditionalCapacity.Replay (twoGuards)
open Feedback.Replay (first)
open BinaryChains.Replay (bridge)

def lift (l : Literal Nat) : Literal Nat :=
  if l.1 == 12 then (40,l.2) else if l.1 == 13 then (27,!l.2) else (l.1+28,l.2)

def extra : CNF Nat := twoGuards.map (List.map lift)
def freshGate : Clause Nat := [(12,true),(41,true),(40,false)]
def extended : CNF Nat := (GuardedRelay.wrapped ++ extra) ++ [freshGate]
def escape : Clause Nat := [(12,true),(41,true)]
def secondBridge : Clause Nat := [(27,false),(40,true)]
def chosen : CNF Nat := [first,bridge,GuardedRelay.target,secondBridge,escape]

#eval do
  let scope : Problem := (extended,chosen)
  let prior := atRound scope 1
  let opened := viable (GuardImplicationTable.build (base (augmented scope prior))) escape
  IO.println s!"First projection: {repr prior}; escape binary-feasible: {opened}; escape residual reply: {repr (Capacity.inspect (residual (augmented scope prior) escape))}"

end CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback.BinaryChains.SharedGuardRelay
