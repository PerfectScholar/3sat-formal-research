import ResidualNAEQuadraticCliqueFiveClosure
import ResidualNAEQuadraticCliqueFiveSelectNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary.Closure

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 5200000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev E := encEnergy
private abbrev Q := encPair U E
private abbrev X := encOption E
private abbrev O := encOption encBool

attribute [local irreducible] FourBoundary.Closure.next Select.next in
theorem next_poly : ComputableInPolyTime (fun q : Nat × Energy => next q.1 q.2) Q X := by
  have report := optionElimWithInput (body := fun (_ : Nat × Energy) (r : Energy) => some r)
    FourBoundary.Closure.next_poly Select.next_poly ((optionSome E).comp (snd Q E))
  exact report.of_enc_eq (fun q => by cases h : FourBoundary.Closure.next q.1 q.2 <;> simp [next,h])

theorem close_poly : ComputableInPolyTime (fun q : Nat × Energy => close q.1 q.2) Q E :=
  FourBoundary.Closure.close_with_poly next_poly (fun _ {_ _} hit => (next_properties hit).2)

attribute [local irreducible] TripleBoundary.run PairBoundary.run close in
theorem run_poly : ComputableInPolyTime (fun q : Nat × Energy => run q.1 q.2) Q O :=
  FourBoundary.or_else_poly TripleBoundary.run_poly (PairBoundary.run_poly.comp ((fst U E).prod close_poly))

attribute [local irreducible] run compile in
theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  let size : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF U := length_list _
  let call := run_poly.comp ((size.comp (fst encCNF E)).prod (snd encCNF E))
  have ready := optionElimWithInput (body := fun (f : CNF Nat) e => run f.length e) compile_poly (const none) call
  exact ready.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms next_poly
#print axioms close_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary.Closure
