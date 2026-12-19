import ResidualNAEQuadraticTwoSumSparseEntry
import ResidualNAEQuadraticTwoSumSparseOrderNative
import ResidualNAEQuadraticTwoSumCycleEntryNative
import ResidualNAEQuadraticTwoSumMatchEntryNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse

open Cslib Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1120000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev S := List Coupling × List Key
private abbrev D := Match.sourceCode
private abbrev W := Match.rowsCode
private abbrev L := Match.layoutCode
private abbrev Ps := Match.sidesCode
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev O := encOption B
private abbrev T := encPair D I
private abbrev E := encEnergy
private abbrev Found := (S × Int) × Layout
private abbrev Ready := ((List Coupling × Layout) × Cycle.Plan) × Int
private abbrev Profile := encPair (encPair (encPair W L) Ps) I

private theorem decide_poly : ComputableInPolyTime (fun p : Ready =>
    Cycle.decidePlan p.1.1.1 p.1.1.2 p.1.2 p.2) Profile O := Cycle.decide_plan_poly

private theorem after_layout_poly : ComputableInPolyTime (fun p : Found =>
    Cycle.decidePlan p.1.1.1 p.2 (order (adjacency p.1.1.1 p.2) p.1.1.2) p.1.2)
    (encPair T L) O := by
  let env := fst T L
  let l := snd T L
  let cs := order_poly.comp (env.fst'.prod l)
  have request : ComputableInPolyTime (fun p : Found =>
    (((p.1.1.1,p.2),order (adjacency p.1.1.1 p.2) p.1.1.2),p.1.2)) (encPair T L) Profile :=
    (((env.fst'.fst').prod l).prod cs).prod env.snd'
  exact (ComputableInPolyTime.comp (encMid := Profile) decide_poly request).of_enc_eq (fun _ => rfl)

theorem solve_poly : ComputableInPolyTime (fun p : S × Int => solve p.1.1 p.1.2 p.2) T O := by
  let src := fst D I
  let ok := RootDebit.symmetric_bias_poly.comp src
  let found := (discover_poly 2).comp src
  let next := optionElimWithInput (body := fun (p : S × Int) (l : Layout) =>
    Cycle.decidePlan p.1.1 l (order (adjacency p.1.1 l) p.1.2) p.2)
    found (const none) after_layout_poly
  refine (ok.ite next (const none)).of_enc_eq ?_
  intro p
  apply congrArg O
  cases h : RootDebit.symmetricBias p.1.1 p.1.2 <;> simp [solve,h]
  cases discover 2 p.1.1 p.1.2 <;> rfl

private theorem check_poly : ComputableInPolyTime (fun p : S => check p.1 p.2) D B :=
  beq (solve_poly.comp ((id' (encIn := D)).prod (const (-1)))) (const (encOut := O) (some false))

theorem recognize_sparse_poly : ComputableInPolyTime recognizeSparse E (encOption E) :=
  recognize_with_poly check_poly

theorem recognize_with_sparse_poly : ComputableInPolyTime recognizeWithSparse E (encOption E) := by
  let someAnswer := (optionSome E).comp (snd E E)
  refine (optionElimWithInput (body := fun (_ : Energy) q => some q)
    recognize_sparse_poly Match.recognize_with_matching_poly someAnswer).of_enc_eq ?_
  intro p
  cases h : recognizeSparse p <;> simp [recognizeWithSparse,h]

#print axioms solve_poly
#print axioms recognize_sparse_poly
#print axioms recognize_with_sparse_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse
