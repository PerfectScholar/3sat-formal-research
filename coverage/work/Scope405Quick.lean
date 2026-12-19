import ResidualScopeConsistencyNative
import DirectRecognitionNative

namespace CanonicalResidual.Coverage.Scope405Probe
open Cslib.Logic.PL Cslib.Complexity SemanticSupport
set_option maxRecDepth 16000
set_option maxHeartbeats 0

def make (rows colors : Nat) : CNF Nat :=
  let opts := List.range colors
  let ids := List.range rows
  let positive := ids.map (fun i => opts.map (fun c => (i*colors+c,true)))
  let negative := ids.flatMap fun i => ids.flatMap fun j =>
    if i < j then opts.map (fun c => [(i*colors+c,false),(j*colors+c,false)]) else []
  negative ++ positive

def candidates : List (Nat × Nat) := [(2,3),(3,3),(4,3)]

def accepts (p : Nat × Nat) : Bool :=
  let f := make p.1 p.2
  (ScopeConsistency.run f).isNone && (DirectRecognition.normalizedSolve 0 f).isSome

#eval candidates.find? accepts

def debug (p : Nat × Nat) :=
  let f := make p.1 p.2
  (p, ScopeConsistency.attempt f, ScopeConsistency.run f,
    DirectRecognition.solve 0 f, DirectRecognition.normalizedSolve 0 f,
    ChoiceLearning.prepareThree 1 f == f, ChoiceRelaxation.solve 1 f)

#eval debug (2,3)

end CanonicalResidual.Coverage.Scope405Probe

