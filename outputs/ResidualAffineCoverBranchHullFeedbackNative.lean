import ResidualAffineCoverBranchHullFeedback
import ResidualAffinePhaseMaskGramHullNative

namespace CanonicalResidual.PhaseJoin.AffineCoverBranchHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Query Denials)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream (encTable)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation
  (initial_poly bitBudget board_bit_bound)

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev G := encSystem
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev P := encPair Ns D
private abbrev Z := encPair Q N
private abbrev Out := encOption encBool
private abbrev Entry := encPair G encIntBin

set_option maxRecDepth 15000
set_option maxHeartbeats 3900000

theorem arm_poly (b : Bool) :
    ComputableInPolyTime (fun p : Query × Nat => arm p.1 p.2 b) Z Q := by
  let q := fst Q N
  let lit := (snd Q N).prod (const (encOut := encBool) b)
  let cut := (cons' (AffineClauseLearning.pin_poly.comp lit) q.fst').prod q.snd'
  exact AffineCoverClosure.close_poly.comp cut

theorem table_poly : ComputableInPolyTime (fun p : Query × Nat => table p.1 p.2) Z encTable := by
  let lo := (arm_poly false).fst'.prod (const (encOut := encIntBin) 1)
  let hi := (arm_poly true).fst'.prod (const (encOut := encIntBin) 1)
  exact cons' lo (cons' hi (const (encOut := encList Entry) []))

theorem report_poly :
    ComputableInPolyTime (fun p : Query × Nat => report p.1 p.2) Z G := by
  let h := Support.hull_poly.comp table_poly
  let useHull := optionElimWithInput (body := fun (_ : Query × Nat) g => g)
    h (const AffineCoverLeaf.bottom) (snd Z G)
  refine useHull.of_enc_eq (fun p => ?_)
  unfold report
  dsimp only [Function.comp_apply]
  cases Support.hull (table p.1 p.2) <;> rfl

private theorem plan_poly : ComputableInPolyTime plan Q P := by
  let denials := snd G D
  let rows := listAppend' (fst G D) ((flatten encEqn).comp denials)
  exact (AffineRows.labels_poly.comp rows).prod denials

theorem collect_poly :
    ComputableInPolyTime (fun p : Plan × Equations => collect p.1 p.2) (encPair P G) G := by
  let args := fst (encPair P G) N
  let query := args.snd'.prod args.fst'.snd'
  let each := report_poly.comp (query.prod (snd (encPair P G) N))
  exact flatMapWithInput (f := fun (p : Plan × Equations) v => report (p.2,p.1.2) v)
    (fst P G).fst' each

theorem advance_poly :
    ComputableInPolyTime (fun p : Plan × Equations => advance p.1 p.2) (encPair P G) G := by
  let base := snd P G
  let next := AffineRelativeBasis.select_poly.comp' (encMid := encPair G G) (base.prod collect_poly)
  exact listAppend' next base

theorem close_poly : ComputableInPolyTime close Q G := by
  let start := initial_poly.comp (fst G D)
  let fuel := unary_add' ((length_list N).comp plan_poly.fst') (const 1)
  let w := plan_poly.fst'.polyBounded_length
  let names := w.mul (((PolyBounded.const 2).mul w).add (.const 1))
  let row := ((PolyBounded.const 2).mul names).add (.const 2)
  have cap : PolyBounded (fun q : Query => (Q q).length) (fun q => bitBudget (Ns (plan q).1).length) :=
    (w.add (.const 1)).mul (((PolyBounded.const 2).mul row).add (.const 1))
  exact iterateWith (par := plan) (step := advance) plan_poly fuel start advance_poly cap
    (fun q i _ => board_bit_bound (rounds_bounded q i))

theorem run_poly : ComputableInPolyTime run Q Out :=
  AffineCoverTwoCuts.ask_poly.comp (close_poly.prod (snd G D))

#print axioms arm_poly
#print axioms table_poly
#print axioms report_poly
#print axioms collect_poly
#print axioms advance_poly
#print axioms close_poly
#print axioms run_poly

end CanonicalResidual.PhaseJoin.AffineCoverBranchHull
