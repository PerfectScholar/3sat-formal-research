import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullCenteredRestrictionClosure
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullCenteredEnergyNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered.Restriction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyRow TallyRows TallyState encTallyRow encTallyRows encTallyState encVector)
open Global (MaskState encMaskState)
open Gram (Vector)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev S := encTallyState
private abbrev G := XORSAT.encoding
private abbrev P := encPlan
private abbrev R := encPair T P
private abbrev Rs := encList R
private abbrev V := encVector
private abbrev C := encCoupling
private abbrev Cs := encList C
private abbrev E := encEnergy
private abbrev O := encOption B
private abbrev X := encPair U S
private abbrev H := encPair N E
private abbrev Y := encPair H T
private abbrev A := encPair H (encPair T I)
private abbrev J := encPair S H

theorem gain_poly : ComputableInPolyTime gain E I := by
  let slack := intBin_sub' (fst I Cs) (Budget.floor_poly.comp (snd I Cs))
  let nonnegative := intBin_le' (const 0) slack
  exact (intBin_add' (nonnegative.ite slack (const 0)) (const 1)).of_enc_eq
    (fun _=>by simp [Function.comp_apply,gain,max_def])

theorem target_vector_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Int=>targetVector p.1 p.2.1 p.2.2)
    (encPair N (encPair T I)) V := by
  let src := snd N (encPair T I)
  let data := (const (encOut:=B) false).prod ((intBin_mul' (const 2) src.snd').prod
    ((const (encOut:=I) 0).prod ((const (encOut:=B) false).prod (const (encOut:=B) true))))
  exact shifted_poly.comp ((fst N (encPair T I)).prod (src.fst'.prod data))

attribute [local irreducible] gain Gram.interactions Gram.diagonal in
theorem force_poly : ComputableInPolyTime (fun p : Energy×Vector=>force p.1 p.2) (encPair E V) E := by
  let e := fst E V
  let v := snd E V
  let d := gain_poly.comp e
  let shifted := intBin_sub' e.fst' (intBin_mul' d (Gram.diagonal_poly.comp v))
  let tail := CliqueBalance.Recover.TripleBoundary.scale_rows_poly.comp (d.prod (Gram.interactions_poly.comp v))
  exact shifted.prod (listAppend' e.snd' tail)

theorem oracle_poly (k : Nat) : ComputableInPolyTime (oracle k) E O :=
  CliqueBalance.Recover.FourBoundary.or_else_poly CliqueBalance.fast_poly (SignedBalanceAffineFeedbackDirect.unified_poly k)

theorem context_poly : ComputableInPolyTime context Rs H := origin_poly.prod raw_poly

attribute [local irreducible] force targetVector oracle in
theorem ask_with_poly (k : Nat) : ComputableInPolyTime (fun p : Context×TallyRow×Int=>askWith k p.1 p.2.1 p.2.2) A O := by
  let ctx := fst H (encPair T I)
  let tail := snd H (encPair T I)
  let v := target_vector_poly.comp (ctx.fst'.prod tail)
  let stamped := force_poly.comp (ctx.snd'.prod v)
  exact (oracle_poly k).comp (CliqueBalance.Recover.normalize_poly.comp stamped)

attribute [local irreducible] askWith in
theorem restrict_row_poly (k : Nat) : ComputableInPolyTime (fun p : Context×TallyRow=>restrictRow k p.1 p.2) Y T := by
  let ctx := fst Y I
  let test := (ask_with_poly k).comp (ctx.fst'.prod (ctx.snd'.prod (snd Y I)))
  let allowed := filterWithInput (test:=fun (p : Context×TallyRow) t=>askWith k p.1 p.2 t != some false)
    (snd H T).snd' (bool_not.comp (beq test (const (encOut:=O) (some false))))
  exact (snd H T).fst'.prod allowed

attribute [local irreducible] restrictRow context reports in
theorem refine_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>refine k p.1 p.2) X S := by
  let stage := (snd U S).prod (context_poly.comp reports_poly)
  let ctx := fst J T
  let row := snd J T
  let new := mapWithInput (f:=fun (p : TallyState×Context) r=>restrictRow k p.2 r)
    (fst S H).snd' ((restrict_row_poly k).comp (ctx.snd'.prod row))
  exact (((fst S H).fst'.prod new).comp stage).of_enc_eq (fun _=>rfl)

theorem row_size (k : Nat) (ctx : Context) (r : TallyRow) : (T (restrictRow k ctx r)).length≤(T r).length := by
  have d := length_encList_sublist I (restrict_sublist k ctx r)
  change (Is (restrictRow k ctx r).2).length≤(Is r.2).length at d
  change (encPair V Is (restrictRow k ctx r)).length≤(encPair V Is r).length
  rw [length_encPair,length_encPair]
  change 2*(V r.1).length+1+(Is (restrictRow k ctx r).2).length≤2*(V r.1).length+1+(Is r.2).length
  omega

theorem refine_size (k cap : Nat) (s : TallyState) : (S (refine k cap s)).length≤(S s).length := by
  have rows : (Ts (refine k cap s).2).length≤(Ts s.2).length := length_encList_map_le T T (fun r _=>row_size k (context (reports cap s)) r)
  change (encPair G Ts (refine k cap s)).length≤(encPair G Ts s).length
  rw [length_encPair,length_encPair]
  change 2*(G s.1).length+1+(Ts (refine k cap s).2).length≤2*(G s.1).length+1+(Ts s.2).length
  omega

theorem iterate_size (k cap n : Nat) (s : TallyState) : (S ((refine k cap)^[n] s)).length≤(S s).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (refine_size k cap _).trans ih

theorem volume_poly : ComputableInPolyTime volume Ts U := by
  apply ((length_list I).comp ((flatten I).comp (map (snd V Is)))).of_enc_eq
  intro rs
  simp [volume,Function.comp_def,List.length_flatten]

attribute [local irreducible] refine in
theorem close_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>close k p.1 p.2) X S := by
  let fuel := unary_add' (volume_poly.comp (snd U S).snd') (const 1)
  have size : PolyBounded (fun p : Nat×TallyState=>(X p).length) (fun p=>(X p).length) := .self
  have next : ComputableInPolyTime (fun p : Nat×TallyState=>refine k p.1 p.2) (encPair U S) S := refine_poly k
  exact iterateWith (par:=Prod.fst) (step:=refine k) (fst U S) fuel (snd U S) next size
    (fun p i hi=>(iterate_size k p.1 i p.2).trans (length_le_encPair_right U S p))

attribute [local irreducible] close Centered.solve in
theorem solve_closed_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solveClosed k p.1 p.2) X O :=
  (Centered.solve_poly k).comp ((fst U S).prod (close_poly k))

attribute [local irreducible] solveClosed Centered.solve in
theorem solve_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solve k p.1 p.2) X O := by
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyState) b=>some b) (solve_closed_poly k)
    (Centered.solve_poly k) ((optionSome B).comp (snd X B))).of_enc_eq
  intro p
  cases h : solveClosed k p.1 p.2 <;> simp [solve,h]

def solveMask (k : Nat) (s : MaskState) : Option Bool := solve k (TallyProject.budget s) (CombinedJoint.maskRun s)

theorem solve_mask_exact (k : Nat) (s : MaskState) (b : Bool) (hit : solveMask k s=some b) :
    b=true↔∃ a,Global.MaskModels s a :=
  (solve_exact k _ _ (CombinedJoint.mask_run_valid s) b hit).trans (CombinedJoint.mask_run_exact s)

attribute [local irreducible] solve CombinedJoint.maskRun in
theorem solve_mask_poly (k : Nat) : ComputableInPolyTime (solveMask k) encMaskState O :=
  (solve_poly k).comp (TallyProject.budget_poly.prod CombinedJoint.mask_run_poly)

def solveBank (k : Nat) (s : State) : Option Bool := solveMask k (Global.reduce s)

theorem solve_bank_exact (k : Nat) (s : State) (b : Bool) (hit : solveBank k s=some b) : b=true↔∃ a,Models s a :=
  (solve_mask_exact k (Global.reduce s) b hit).trans (Global.reduce_exact s)

attribute [local irreducible] solveMask Global.reduce in
theorem solve_bank_poly (k : Nat) : ComputableInPolyTime (solveBank k) (encPair XORSAT.encoding encBalances) O :=
  (solve_mask_poly k).comp Global.reduce_poly

#print axioms force_poly
#print axioms ask_with_poly
#print axioms refine_poly
#print axioms refine_size
#print axioms close_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered.Restriction
