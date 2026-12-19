import ResidualNAEQuadraticCliqueCompilerMass
import ResidualNAEQuadraticCliqueRecoveredThreshold

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.CompilerControls

open Cslib.Logic.PL

set_option maxHeartbeats 7500000
set_option maxRecDepth 28000

private def triples4 : List (List Nat) := [[0,1,2],[0,1,3],[0,2,3],[1,2,3]]
private def triples5 : List (List Nat) := triples4 ++ [[0,1,4],[0,2,4],[0,3,4],[1,2,4],[1,3,4],[2,3,4]]

private def clauses (copies : Nat) (triples : List (List Nat)) : CNF Nat :=
  triples.flatMap (fun ns =>
    let row := ns.map (fun x => (x,true))
    (List.replicate copies [row,row.map flipLiteral]).flatten)

private def four : CNF Nat := clauses 2 triples4
private def five : CNF Nat := clauses 3 triples5

private def observed (f : CNF Nat) : Option (Nat × Int × Nat × Int × Option Bool) :=
  (compile f).bind (fun e => (recover e).map (fun rows =>
    (f.length,e.1,diagonal rows,e.1+(diagonal rows : Int),fast 0 e)))

#eval (observed four,observed five)

theorem compiler_boundary_replay :
    four.length = 16 ∧ five.length = 60 ∧
      (observed four).map (fun p => p.2.2.2.1) = some 0 ∧
      (observed five).map (fun p => p.2.2.2.1) = some (-15) ∧
      (compile four).bind (fast 0) = some true ∧ (compile five).bind (fast 0) = some false := by
  decide +kernel

#print axioms compiler_boundary_replay

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.CompilerControls
