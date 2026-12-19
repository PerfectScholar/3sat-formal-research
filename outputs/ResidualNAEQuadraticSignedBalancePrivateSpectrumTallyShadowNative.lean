import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyShadow

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyShadow

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Gram (Vector)
open Direction (TallyRow TallyRows TallyState encVector encTallyRow encTallyRows encTallyState)
open Global (MaskState encMaskState)
open CanonicalResidual.PhaseJoin.AffineRows (Equations encEqn)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
set_option maxHeartbeats 1700000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev BB := encPair B B
private abbrev V := encVector
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev S := encTallyState
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev X := encPair U S
private abbrev Q := encPair U T
private abbrev P := encPair U (encPair T B)
private abbrev R := encPair U (encPair G T)
private abbrev D := encPair V (encPair BB (encPair Is Is))
private abbrev O := encOption B

theorem possible_poly : ComputableInPolyTime (fun q : Nat×TallyRow×Bool=>possible q.1 q.2.1 q.2.2) P B := by
  let ctx := fst P I
  let r := ctx.snd'.fst'
  let z := snd P I
  let test := bool_and' (contains r.snd' z) (TallyAffine.residue_poly.comp (r.fst'.prod (ctx.snd'.snd'.prod z)))
  let live := TallyProject.reachable_poly.comp ((fst U (encPair T B)).prod (snd U (encPair T B)).fst'.fst')
  exact anyWithInput (test:=fun (q : Nat×TallyRow×Bool) z=>q.2.1.2.contains z && TallyAffine.residue q.2.1.1 q.2.2 z) live test

theorem row_shadow_poly : ComputableInPolyTime (fun q : Nat×TallyRow=>rowShadow q.1 q.2) Q G := by
  let cap := fst U T
  let r := snd U T
  let p := possible_poly.comp (cap.prod (r.prod (const false)))
  let q := possible_poly.comp (cap.prod (r.prod (const true)))
  let zero := TallyAffine.equation_poly.comp (r.fst'.prod (const false))
  let one := TallyAffine.equation_poly.comp (r.fst'.prod (const true))
  let a := p.ite (const (encOut:=G) []) (cons' one (const []))
  let b := q.ite (const (encOut:=G) []) (cons' zero (const []))
  exact listAppend' a b

theorem shadow_poly : ComputableInPolyTime (fun q : Nat×TallyState=>shadow q.1 q.2) X G := by
  let src := snd U S
  let args := (fst X T).fst'.prod (snd X T)
  let rows := flatMapWithInput (encB:=E) (f:=fun (q : Nat×TallyState) r=>rowShadow q.1 r)
    src.snd' (row_shadow_poly.comp args)
  exact listAppend' src.fst' rows

theorem allowed_poly : ComputableInPolyTime (fun q : Equations×Vector×Bool=>allowed q.1 q.2.1 q.2.2)
    (encPair G (encPair V B)) B := by
  let row := TallyAffine.equation_poly.comp (snd G (encPair V B))
  exact XORSAT.computableInPolyTime_solve.comp (cons' row (fst G (encPair V B)))

def flags (g : Equations) (v : Vector) : Bool×Bool := (allowed g v false,allowed g v true)
def admitWith (v : Vector) (bits : Bool×Bool) (z : Int) : Bool :=
  (bits.1 && TallyAffine.residue v false z) || (bits.2 && TallyAffine.residue v true z)

theorem admit_with_exact (g : Equations) (v : Vector) (z : Int) : admitWith v (flags g v) z=admitted g v z := rfl

theorem flags_poly : ComputableInPolyTime (fun q : Equations×Vector=>flags q.1 q.2) (encPair G V) BB := by
  let g := fst G V
  let v := snd G V
  exact (allowed_poly.comp (g.prod (v.prod (const false)))).prod
    (allowed_poly.comp (g.prod (v.prod (const true))))

theorem admit_with_poly : ComputableInPolyTime (fun q : Vector×(Bool×Bool)×Int=>admitWith q.1 q.2.1 q.2.2)
    (encPair V (encPair BB I)) B := by
  let v := fst V (encPair BB I)
  let b := (snd V (encPair BB I)).fst'
  let z := (snd V (encPair BB I)).snd'
  let zero := TallyAffine.residue_poly.comp (v.prod ((const false).prod z))
  let one := TallyAffine.residue_poly.comp (v.prod ((const true).prod z))
  exact bool_or' (bool_and' b.fst' zero) (bool_and' b.snd' one)

private def prepared (cap : Nat) (g : Equations) (r : TallyRow) : Vector×(Bool×Bool)×List Int×List Int :=
  (r.1,flags g r.1,r.2,TallyProject.reachable cap r.1)

theorem prepared_poly : ComputableInPolyTime (fun q : Nat×Equations×TallyRow=>prepared q.1 q.2.1 q.2.2) R D := by
  let cap := fst U (encPair G T)
  let g := (snd U (encPair G T)).fst'
  let r := (snd U (encPair G T)).snd'
  let v := r.fst'
  let bs := flags_poly.comp (g.prod v)
  let live := TallyProject.reachable_poly.comp (cap.prod v)
  exact v.prod (bs.prod (r.snd'.prod live))

theorem universal_poly : ComputableInPolyTime (fun q : Nat×Equations×TallyRow=>universal q.1 q.2.1 q.2.2) R B := by
  let d := fst D I
  let z := snd D I
  let admissible := admit_with_poly.comp (d.fst'.prod (d.snd'.fst'.prod z))
  let valid := contains d.snd'.snd'.fst' z
  let test := bool_or' (bool_not.comp admissible) valid
  let finish := allWithInput (test:=fun (q : Vector×(Bool×Bool)×List Int×List Int) z=> !admitWith q.1 q.2.1 z || q.2.2.1.contains z)
    (snd V (encPair BB (encPair Is Is))).snd'.snd' test
  exact (finish.comp prepared_poly).of_enc_eq (fun _=>by simp [universal,prepared,admit_with_exact,Function.comp_apply])

theorem shrink_poly : ComputableInPolyTime (fun q : Nat×Equations×TallyRow=>shrink q.1 q.2.1 q.2.2) R T := by
  let d := fst D I
  let z := snd D I
  let admissible := admit_with_poly.comp (d.fst'.prod (d.snd'.fst'.prod z))
  let valid := contains d.snd'.snd'.fst' z
  let finish := filterWithInput (test:=fun (q : Vector×(Bool×Bool)×List Int×List Int) z=>q.2.2.1.contains z && admitWith q.1 q.2.1 z)
    (snd V (encPair BB (encPair Is Is))).snd'.snd' (bool_and' valid admissible)
  exact (((fst V (encPair BB (encPair Is Is))).prod finish).comp prepared_poly).of_enc_eq (fun _=>by
    simp [shrink,prepared,admit_with_exact,Function.comp_apply])

theorem prune_poly : ComputableInPolyTime (fun q : Nat×TallyState=>prune q.1 q.2) X S := by
  let stage := (fst U S).prod (shadow_poly.prod (snd U S).snd')
  let A := encPair U (encPair G Ts)
  let src := fst A T
  let row := snd A T
  let args := src.fst'.prod (src.snd'.fst'.prod row)
  let keep := filterWithInput (test:=fun (q : Nat×Equations×TallyRows) r=> !universal q.1 q.2.1 r)
    (snd U (encPair G Ts)).snd' (bool_not.comp (universal_poly.comp args))
  let out := mapWithInput (f:=fun (q : Nat×Equations×TallyRows) r=>shrink q.1 q.2.1 r) keep (shrink_poly.comp args)
  exact (((snd U (encPair G Ts)).fst'.prod out).comp stage).of_enc_eq (fun _=>rfl)

theorem solve_poly : ComputableInPolyTime (fun q : Nat×TallyState=>solve q.1 q.2) X O :=
  TallyAffine.decide_affine_poly.comp prune_poly

def solveMask (s : MaskState) : Option Bool := solve (TallyProject.budget s) (Combined.maskRun s)

theorem solve_mask_exact (s : MaskState) (b : Bool) (hit : solveMask s=some b) : b=true↔∃ a,Global.MaskModels s a :=
  (solve_exact _ _ b (Combined.mask_run_valid s) hit).trans (Combined.mask_run_exact s)

attribute [local irreducible] solve Combined.maskRun in
theorem solve_mask_poly : ComputableInPolyTime solveMask encMaskState O :=
  solve_poly.comp (TallyProject.budget_poly.prod Combined.mask_run_poly)

def solveBank (s : State) : Option Bool := solveMask (Global.reduce s)

theorem solve_bank_exact (s : State) (b : Bool) (hit : solveBank s=some b) : b=true↔∃ a,Models s a :=
  (solve_mask_exact (Global.reduce s) b hit).trans (Global.reduce_exact s)

attribute [local irreducible] solveMask Global.reduce in
theorem solve_bank_poly : ComputableInPolyTime solveBank (encPair XORSAT.encoding encBalances) O := solve_mask_poly.comp Global.reduce_poly

#print axioms possible_poly
#print axioms admit_with_exact
#print axioms universal_poly
#print axioms prune_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyShadow
