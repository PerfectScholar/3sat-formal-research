import ResidualNAEQuadraticCliqueCompilerReach

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Scaled.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 10000000
set_option maxRecDepth 40000

private def paired (c : Clause Nat) : CNF Nat := [c,c.map flipLiteral]

private def pairOnly (a b aux : Nat) : CNF Nat :=
  paired [(a,true),(b,true),(aux,true)] ++ paired [(a,true),(b,true),(aux,false)]

private def repeatCNF (copies : Nat) (f : CNF Nat) : CNF Nat := (List.replicate copies f).flatten

def sat : CNF Nat := paired [(0,true),(1,true),(2,true)] ++ paired [(0,true),(1,true),(2,true)] ++
  repeatCNF 3 (pairOnly 0 2 4) ++ repeatCNF 3 (pairOnly 1 2 5)

def unsat : CNF Nat := pairOnly 0 1 3 ++ repeatCNF 4 (pairOnly 0 2 4) ++ repeatCNF 4 (pairOnly 1 2 5)

private def rows : List Coupling := [((0,1),4),((0,2),16),((1,2),16)]

private def observe (f : CNF Nat) := (compile f).map (fun e =>
  let c := Budget.normalize e
  let fs := candidate c.2 (liveNames c.2)
  (f.length,e.1,e.2,fs.1,vertexSum fs.2,Recover.fast 1 e,fastCompiled f.length e))

#eval (observe sat,observe unsat)

theorem equal_couplings_distinct_thresholds :
    compile sat = some (-28,rows) ∧ compile unsat = some (-36,rows) := by
  decide +kernel

theorem matched_scaled_replay :
    (compile sat).bind (Recover.fast 1) = none ∧ (compile unsat).bind (Recover.fast 1) = none ∧
      (compile sat).bind (fastCompiled sat.length) = some true ∧
      (compile unsat).bind (fastCompiled unsat.length) = some false := by
  decide +kernel

theorem four_vertex_perturbation :
    (recoverOn (uniform [0,1,2,3] 2) [0,1,2,3]).isSome = true ∧
      recoverOn ((uniform [0,1,2,3] 2).map (fun r => if r.1 == (2,3) then (r.1,3) else r))
        [0,1,2,3] = none := by
  decide +kernel

#print axioms equal_couplings_distinct_thresholds
#print axioms matched_scaled_replay
#print axioms four_vertex_perturbation

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Scaled.Controls
