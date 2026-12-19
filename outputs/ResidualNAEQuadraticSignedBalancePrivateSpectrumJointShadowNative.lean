import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointShadow

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointShadow

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encVertices encBalances)
open Direction (TallyRow TallyRows TallyState encVector encTallyRow encTallyRows encTallyState)
open Global (MaskState encMaskState)
open CanonicalResidual.PhaseJoin.AffineRows (Equations encEqn)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev K := encPair B B
private abbrev Ks := encList K
private abbrev V := encVector
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev S := encTallyState
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev Pt := JointReach.encPoint
private abbrev Pts := JointReach.encPoints
private abbrev Q := encPair U (encPair T T)
private abbrev R := encPair T (encPair T K)
private abbrev F := encPair T (encPair T (encPair Ks K))
private abbrev X := encPair U S
private abbrev O := encOption B

theorem feasible_poly : ComputableInPolyTime (fun z : Nat×TallyRow×TallyRow=>feasible z.1 z.2.1 z.2.2) Q Pts := by
  let r := (snd U (encPair T T)).fst'
  let q := (snd U (encPair T T)).snd'
  let live := JointReach.aligned_reach_poly.comp ((fst U (encPair T T)).prod (r.fst'.prod q.fst'))
  let ctx := (fst Q Pt).snd'
  let z := snd Q Pt
  let test := bool_and' (contains ctx.fst'.snd' z.fst') (contains ctx.snd'.snd' z.snd')
  exact filterWithInput (test:=fun (p : Nat×TallyRow×TallyRow) z=>p.2.1.2.contains z.1 && p.2.2.2.contains z.2) live test

theorem bit_image_poly : ComputableInPolyTime (fun z : TallyRow×TallyRow×JointReach.Point=>bitImage z.1 z.2.1 z.2.2)
    (encPair T (encPair T Pt)) K := by
  let r := fst T (encPair T Pt)
  let q := (snd T (encPair T Pt)).fst'
  let z := (snd T (encPair T Pt)).snd'
  exact (TallyAffine.residue_poly.comp (r.fst'.prod ((const true).prod z.fst'))).prod
    (TallyAffine.residue_poly.comp (q.fst'.prod ((const true).prod z.snd')))

attribute [local irreducible] bitImage in
theorem image_poly : ComputableInPolyTime (fun z : Nat×TallyRow×TallyRow=>image z.1 z.2.1 z.2.2) Q Ks := by
  let ctx := (fst Q Pt).snd'
  let args := ctx.fst'.prod (ctx.snd'.prod (snd Q Pt))
  let data := mapWithInput (f:=fun (z : Nat×TallyRow×TallyRow) p=>bitImage z.2.1 z.2.2 p) feasible_poly (bit_image_poly.comp args)
  exact (AutarkyProfile.dedup_poly K).comp data

theorem linear_form_poly : ComputableInPolyTime (fun z : Form×Tags=>linearForm z.1 z.2) (encPair K K) B := by
  let f := fst K K
  let z := snd K K
  exact bool_xor.comp ((bool_and' f.fst' z.fst').prod (bool_and' f.snd' z.snd'))

theorem form_core_poly : ComputableInPolyTime (fun z : TallyRow×TallyRow×Form=>formCore z.1 z.2.1 z.2.2) R encVertices := by
  let r := fst T (encPair T K)
  let q := (snd T (encPair T K)).fst'
  let f := (snd T (encPair T K)).snd'
  let a := f.fst'.ite (TallyAffine.parity_core_poly.comp r.fst') (const [])
  let b := f.snd'.ite (TallyAffine.parity_core_poly.comp q.fst') (const [])
  exact listAppend' a b

theorem form_equation_poly : ComputableInPolyTime (fun z : (TallyRow×TallyRow×Form)×Bool=>formEquation z.1.1 z.1.2.1 z.1.2.2 z.2)
    (encPair R B) E := WidePortObstruction.ParityRow.Bank.equation_poly.comp ((form_core_poly.comp (fst R B)).prod (snd R B))

theorem possible_poly : ComputableInPolyTime (fun z : List Tags×Form×Bool=>possible z.1 z.2.1 z.2.2)
    (encPair Ks (encPair K B)) B := by
  let A := encPair Ks (encPair K B)
  let ctx := (fst A K).snd'
  let value := linear_form_poly.comp (ctx.fst'.prod (snd A K))
  exact anyWithInput (test:=fun (z : List Tags×Form×Bool) b=>linearForm z.2.1 b==z.2.2) (fst Ks (encPair K B)) (beq value ctx.snd')

theorem form_shadow_poly : ComputableInPolyTime (fun z : TallyRow×TallyRow×List Tags×Form=>formShadow z.1 z.2.1 z.2.2.1 z.2.2.2) F G := by
  let r := fst T (encPair T (encPair Ks K))
  let q := (snd T (encPair T (encPair Ks K))).fst'
  let xs := (snd T (encPair T (encPair Ks K))).snd'.fst'
  let f := (snd T (encPair T (encPair Ks K))).snd'.snd'
  let args := r.prod (q.prod f)
  let zero := possible_poly.comp (xs.prod (f.prod (const false)))
  let one := possible_poly.comp (xs.prod (f.prod (const true)))
  let eq0 := form_equation_poly.comp (args.prod (const false))
  let eq1 := form_equation_poly.comp (args.prod (const true))
  let a := zero.ite (const (encOut:=G) []) (cons' eq1 (const []))
  let b := one.ite (const (encOut:=G) []) (cons' eq0 (const []))
  exact listAppend' a b

theorem pair_shadow_poly : ComputableInPolyTime (fun z : Nat×TallyRow×TallyRow=>pairShadow z.1 z.2.1 z.2.2) Q G := by
  let rr := snd U (encPair T T)
  let stage := rr.fst'.prod (rr.snd'.prod image_poly)
  let P := encPair T (encPair T Ks)
  let p := fst P K
  let args := p.fst'.prod (p.snd'.fst'.prod (p.snd'.snd'.prod (snd P K)))
  let finish := flatMapWithInput (f:=fun (p : TallyRow×TallyRow×List Tags) f=>formShadow p.1 p.2.1 p.2.2 f)
    (const (encOut:=Ks) forms) (form_shadow_poly.comp args)
  exact finish.comp stage

attribute [local irreducible] pairShadow TallyShadow.shadow in
theorem shadow_poly : ComputableInPolyTime (fun z : Nat×TallyState=>shadow z.1 z.2) X G := by
  let P := encPair T T
  have pairs : ComputableInPolyTime (fun z : Nat×TallyState=>CliqueBalance.pairs z.2.2) X (encList P) :=
    (CliqueBalance.pairs_poly T).comp (snd U S).snd'
  let args := (fst X P).fst'.prod (snd X P)
  have answer : ComputableInPolyTime (fun z : (Nat×TallyState)×(TallyRow×TallyRow)=>pairShadow z.1.1 z.2.1 z.2.2) (encPair X P) G :=
    pair_shadow_poly.comp args
  let all := flatMapWithInput (encB:=E) (f:=fun (z : Nat×TallyState) p=>pairShadow z.1 p.1 p.2) pairs answer
  unfold shadow
  exact listAppend' TallyShadow.shadow_poly all

theorem prune_poly : ComputableInPolyTime (fun z : Nat×TallyState=>prune z.1 z.2) X S := by
  let stage := (fst U S).prod (shadow_poly.prod (snd U S).snd')
  let A := encPair U (encPair G Ts)
  let src := fst A T
  let row := snd A T
  let args := src.fst'.prod (src.snd'.fst'.prod row)
  let keep := filterWithInput (test:=fun (q : Nat×Equations×TallyRows) r=> !TallyShadow.universal q.1 q.2.1 r)
    (snd U (encPair G Ts)).snd' (bool_not.comp (TallyShadow.universal_poly.comp args))
  let out := mapWithInput (f:=fun (q : Nat×Equations×TallyRows) r=>TallyShadow.shrink q.1 q.2.1 r) keep (TallyShadow.shrink_poly.comp args)
  exact (((snd U (encPair G Ts)).fst'.prod out).comp stage).of_enc_eq (fun _=>rfl)

theorem solve_poly : ComputableInPolyTime (fun z : Nat×TallyState=>solve z.1 z.2) X O :=
  TallyAffine.decide_affine_poly.comp prune_poly

def solveMask (s : MaskState) : Option Bool := solve (TallyProject.budget s) (CombinedJoint.maskRun s)

theorem solve_mask_exact (s : MaskState) (b : Bool) (hit : solveMask s=some b) : b=true↔∃ a,Global.MaskModels s a :=
  (solve_exact _ _ b (CombinedJoint.mask_run_valid s) hit).trans (CombinedJoint.mask_run_exact s)

attribute [local irreducible] solve CombinedJoint.maskRun in
theorem solve_mask_poly : ComputableInPolyTime solveMask encMaskState O :=
  solve_poly.comp (TallyProject.budget_poly.prod CombinedJoint.mask_run_poly)

def solveBank (s : State) : Option Bool := solveMask (Global.reduce s)

theorem solve_bank_exact (s : State) (b : Bool) (hit : solveBank s=some b) : b=true↔∃ a,Models s a :=
  (solve_mask_exact (Global.reduce s) b hit).trans (Global.reduce_exact s)

attribute [local irreducible] solveMask Global.reduce in
theorem solve_bank_poly : ComputableInPolyTime solveBank (encPair XORSAT.encoding encBalances) O := solve_mask_poly.comp Global.reduce_poly

#print axioms image_poly
#print axioms pair_shadow_poly
#print axioms shadow_poly
#print axioms prune_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointShadow
