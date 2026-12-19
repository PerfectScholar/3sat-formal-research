import ResidualAffineCoverSlackClosure
import ResidualAffineCoverSlackHullNative
import ResidualAffineCoverBranchHullFeedbackNative
import ResidualAffineCoverMultiplicityNative

namespace CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encEqn encSystem)
open AffineRelativeBasis (select)
open AffineCoverLeaf (Query Denials bottom)
open AffineCoverBranchHull (Plan plan)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
  (Table encTable encEntry)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation
  (initial_poly bitBudget board_bit_bound)

set_option maxRecDepth 16500
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev G := encSystem
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev P := encPair Ns D
private abbrev W := encPair G (encPair D D)
private abbrev Pair := encPair G G
private abbrev S := encPair B G
private abbrev O := encOption B
private abbrev Job := encPair P G

theorem prepare_poly : ComputableInPolyTime prepare Q W := by
  let single := mapWithInput (f := fun (q : Query) d => d ++ q.1) (snd G D)
    (listAppend' (snd Q G) (fst Q G).fst')
  let de := snd Q Pair
  let es := listAppend' (listAppend' de.fst' de.snd') (fst Q Pair).fst'
  let pairs := mapWithInput (f := fun (q : Query) (de : Equations × Equations) => (de.1 ++ de.2) ++ q.1)
    (AffineCoverMultiplicity.pairs_poly.comp (snd G D)) es
  exact (fst G D).prod (single.prod pairs)

theorem weightedTable_poly : ComputableInPolyTime (fun p : Nat × Prepared => weightedTable p.1 p.2)
    (encPair N W) encTable := by
  let J := encPair N W
  let k := intBin_natCast.comp (fst N W)
  let w := snd N W
  let head := w.fst'.prod (intBin_mul' k (intBin_add' k (const 1)))
  let middle := mapWithInput (f := fun (p : Nat × Prepared) d => (d,-2*(p.1 : Int))) w.snd'.fst'
    ((snd J G).prod ((intBin_mul' (const (-2 : Int)) k).comp (fst J G)))
  let tail := (map ((id' (encIn := G)).prod (const (2 : Int) (encOut := I)))).comp w.snd'.snd'
  exact cons' head (listAppend' middle tail)

attribute [local irreducible] weightedTable Nonnegative.hull in
theorem report_poly : ComputableInPolyTime (fun p : Nat × Prepared => report p.1 p.2) (encPair N W) G := by
  let answer := Nonnegative.hull_poly.comp weightedTable_poly
  exact optionGetDWithInput answer (const bottom)

attribute [local irreducible] prepare report in
theorem collect_poly : ComputableInPolyTime (fun p : Plan × Equations => collect p.1 p.2) Job G := by
  let args := encPair U W
  let many := (length_list G).comp (fst P G).snd'
  let compiled := prepare_poly.comp ((snd P G).prod (fst P G).snd')
  let scan := range.comp (fst U W)
  let index := unary_to_binary.comp (unary_add' (snd args U) (const 1))
  let each := report_poly.comp (index.prod (fst args U).snd')
  have output : ComputableInPolyTime
      (fun p : Nat × Prepared => (List.range p.1).flatMap (fun i => report (i+1) p.2)) args G :=
    flatMapWithInput (f := fun (p : Nat × Prepared) i => report (i+1) p.2) scan each
  exact output.comp (many.prod compiled)

attribute [local irreducible] collect select in
theorem advance_poly : ComputableInPolyTime (fun p : Plan × Equations => advance p.1 p.2) Job G := by
  unfold advance
  let base := snd P G
  let next := AffineRelativeBasis.select_poly.comp' (encMid := encPair G G) (base.prod collect_poly)
  exact listAppend' next base

attribute [local irreducible] advance in
theorem tick_poly : ComputableInPolyTime (fun p : Plan × Frame => tick p.1 p.2) (encPair P S) S := by
  let J := encPair P S
  let keep := snd P S
  let prepared := (fst P S).prod keep.snd'
  let grow := advance_poly.comp prepared
  let pick := keep.snd'.prod grow
  let both := (beq (snd G G) (fst G G)).prod (snd G G)
  exact (keep.fst'.ite keep (both.comp pick)).of_enc_eq
    (fun p => by simp only [tick,Function.comp_apply])

private theorem plan_poly : ComputableInPolyTime plan Q P := by
  let denials := snd G D
  let rows := listAppend' (fst G D) ((flatten encEqn).comp denials)
  exact (AffineRows.labels_poly.comp rows).prod denials

attribute [local irreducible] advance tick plan in
theorem finishBoard_poly : ComputableInPolyTime finishBoard Q G := by
  let start := (const (encOut := B) false).prod (initial_poly.comp (fst G D))
  let fuel := unary_add' ((length_list N).comp plan_poly.fst') (const 1)
  let w := plan_poly.fst'.polyBounded_length
  let names := w.mul (((PolyBounded.const 2).mul w).add (.const 1))
  let row := ((PolyBounded.const 2).mul names).add (.const 2)
  have cap : PolyBounded (fun q : Query => (Q q).length)
      (fun q => bitBudget (Ns (plan q).1).length + 3) :=
    ((w.add (.const 1)).mul (((PolyBounded.const 2).mul row).add (.const 1))).add (.const 3)
  have machine := iterateWith (par := plan) (step := tick) plan_poly fuel start tick_poly cap
    (fun q i _ => by
      have bound := board_bit_bound (rounds_bounded q i)
      change (G (rounds q i)).length ≤ bitBudget (Ns (plan q).1).length at bound
      have same := (loop_valid q i).2
      change (S (loop q i)).length ≤ _
      rw [length_encPair]
      simp only [B,encBool_apply,List.length_cons,List.length_nil,same]
      omega)
  exact (snd B G).comp machine

attribute [local irreducible] finishBoard AffineCoverMultiplicity.run AffineCoverPhaseBudget.run in
theorem run_poly : ComputableInPolyTime run Q O := by
  have raised := optionElimWithInput (body := fun (_ : Query) b => some b)
    AffineCoverMultiplicity.run_poly AffineCoverPhaseBudget.run_poly ((optionSome B).comp (snd Q B))
  have solve : ComputableInPolyTime solveReduced Q O :=
    raised.of_enc_eq (fun q => by unfold solveReduced; cases AffineCoverMultiplicity.run q <;> rfl)
  exact solve.comp (finishBoard_poly.prod (snd G D))

#print axioms prepare_poly
#print axioms weightedTable_poly
#print axioms report_poly
#print axioms collect_poly
#print axioms advance_poly
#print axioms tick_poly
#print axioms finishBoard_poly
#print axioms run_poly

end CanonicalResidual.PhaseJoin.AffineCoverSlackHull.Closure
