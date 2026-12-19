import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagCover

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyRow TallyRows TallyState encTallyRow encTallyRows encTallyState)
open Global (MaskState encMaskState)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
open JointShadow (Tags)
set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encPair B B
private abbrev Ks := encList K
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev S := encTallyState
private abbrev G := XORSAT.encoding
private abbrev R := encPair T (encPair T Ks)
private abbrev Rs := encList R
private abbrev Ce := encPair R B
private abbrev Cs := encList Ce
private abbrev Pl := encPair Cs G
private abbrev Pt := JointReach.encPoint
private abbrev Pts := JointReach.encPoints
private abbrev C := encCNF
private abbrev Q := encPair G C
private abbrev X := encPair U S
private abbrev O := encOption B

theorem fits_poly : ComputableInPolyTime (fun z : TallyRow×TallyRow×JointReach.Point=>fits z.1 z.2.1 z.2.2)
    (encPair T (encPair T Pt)) B := by
  let r := fst T (encPair T Pt)
  let q := (snd T (encPair T Pt)).fst'
  let z := (snd T (encPair T Pt)).snd'
  exact bool_and' (contains r.snd' z.fst') (contains q.snd' z.snd')

private abbrev A := encPair T (encPair T Pts)

theorem summarize_poly : ComputableInPolyTime (fun z : TallyRow×TallyRow×List JointReach.Point=>summarize z.1 z.2.1 z.2.2) A Ce := by
  let src := fst A Pt
  let args := src.fst'.prod (src.snd'.fst'.prod (snd A Pt))
  let keep := filterWithInput (test:=fun (z : TallyRow×TallyRow×List JointReach.Point) p=>fits z.1 z.2.1 p)
    (snd T (encPair T Pts)).snd' (fits_poly.comp args)
  let values := mapWithInput (f:=fun (z : TallyRow×TallyRow×List JointReach.Point) p=>JointShadow.bitImage z.1 z.2.1 p)
    keep (JointShadow.bit_image_poly.comp args)
  let image := (AutarkyProfile.dedup_poly K).comp values
  let ctx := fst (encPair A Ks) Pt
  let point := snd (encPair A Ks) Pt
  let inputs := ctx.fst'.fst'.prod (ctx.fst'.snd'.fst'.prod point)
  let bit := JointShadow.bit_image_poly.comp inputs
  let good := fits_poly.comp inputs
  let test := bool_or' (bool_not.comp (contains ctx.snd' bit)) good
  let complete := allWithInput (test:=fun (z : (TallyRow×TallyRow×List JointReach.Point)×List Tags) p=>
      !z.2.contains (JointShadow.bitImage z.1.1 z.1.2.1 p) || fits z.1.1 z.1.2.1 p)
    (fst A Ks).snd'.snd' test
  let report := (fst A Ks).fst'.prod ((fst A Ks).snd'.fst'.prod (snd A Ks))
  exact (report.prod complete).comp ((id' (encIn:=A)).prod image)

theorem inspect_poly : ComputableInPolyTime (fun z : Nat×TallyRow×TallyRow=>inspect z.1 z.2.1 z.2.2)
    (encPair U (encPair T T)) Ce := by
  let rows := snd U (encPair T T)
  let pts := JointReach.aligned_reach_poly.comp ((fst U (encPair T T)).prod (rows.fst'.fst'.prod rows.snd'.fst'))
  exact summarize_poly.comp (rows.fst'.prod (rows.snd'.prod pts))

attribute [local irreducible] inspect in
theorem cells_poly : ComputableInPolyTime (fun z : Nat×TallyState=>cells z.1 z.2) X Cs := by
  let P := encPair T T
  have pairs : ComputableInPolyTime (fun z : Nat×TallyState=>CliqueBalance.pairs z.2.2) X (encList P) :=
    (CliqueBalance.pairs_poly T).comp (snd U S).snd'
  have body : ComputableInPolyTime (fun z : (Nat×TallyState)×(TallyRow×TallyRow)=>inspect z.1.1 z.2.1 z.2.2)
      (encPair X P) Ce := inspect_poly.comp ((fst X P).fst'.prod (snd X P))
  exact mapWithInput (encB:=Ce) (f:=fun (z : Nat×TallyState) (p : TallyRow×TallyRow)=>inspect z.1 p.1 p.2) pairs body

theorem report_list_poly : ComputableInPolyTime reportList Cs Rs := map (fst R B)

theorem provided_poly : ComputableInPolyTime provided Ce Ts := by
  let p := fst R B
  exact (snd R B).ite (cons' p.fst' (cons' p.snd'.fst' (const []))) (const [])

attribute [local irreducible] provided in
theorem covered_rows_poly : ComputableInPolyTime coveredRows Cs Ts :=
  flatMapWithInput (encB:=T) (f:=fun (_ : Cells) c=>provided c) id' (provided_poly.comp (snd Cs Ce))

theorem covers_poly : ComputableInPolyTime (fun z : TallyRows×Cells=>covers z.1 z.2) (encPair Ts Cs) B := by
  let stage := (fst Ts Cs).prod (covered_rows_poly.comp (snd Ts Cs))
  let test := contains (fst (encPair Ts Ts) T).snd' (snd (encPair Ts Ts) T)
  let done := allWithInput (test:=fun (p : TallyRows×TallyRows) r=>p.2.contains r) (fst Ts Ts) test
  exact done.comp stage

attribute [local irreducible] cells reportList TagClosure.preparedClose TallyShadow.shadow in
theorem plan_poly : ComputableInPolyTime (fun z : Nat×TallyState=>plan z.1 z.2) X Pl := by
  let stage := cells_poly.prod TallyShadow.shadow_poly
  let result := TagClosure.prepared_close_poly.fst'.comp ((report_list_poly.comp (fst Cs G)).prod (snd Cs G))
  exact ((fst Cs G).prod result).comp stage

theorem query_poly : ComputableInPolyTime query Pl Q :=
  TagDenial.query_poly.comp ((snd Cs G).prod (report_list_poly.comp (fst Cs G)))

attribute [local irreducible] AffineBinaryAbsorption.solveBinary in
theorem terminal_poly : ComputableInPolyTime (fun z : Bool×Query=>terminal z.1 z.2) (encPair B Q) O := by
  let q := snd B Q
  let fast := TwoSAT.computableInPolyTime_solve.comp q.snd'
  let mixed := AffineBinaryAbsorption.solveBinary_poly.comp q
  let data := fst (encPair B Q) B
  let result := (snd (encPair B Q) B).ite
    (data.fst'.ite (const (encOut:=O) (some true)) (const none)) (const (some false))
  let next := optionElimWithInput (body:=fun (z : Bool×Query) b=> if b then if z.1 then some true else none else some false)
    mixed (const (encOut:=O) none) result
  apply (fast.ite next (const (some false))).of_enc_eq
  intro z
  cases h : TwoSAT.solve z.2.2 <;> cases m : AffineBinaryAbsorption.solveBinary z.2 <;>
    simp [terminal,Function.comp_apply,h,m]
  rename_i b
  cases b <;> simp

attribute [local irreducible] terminal query covers TallyAffine.decideAffine TallyShadow.kept TallyShadow.shrink in
theorem finish_poly : ComputableInPolyTime (fun z : Nat×TallyRows×Plan=>finish z.1 z.2.1 z.2.2)
    (encPair U (encPair Ts Pl)) O := by
  let ctx := snd U (encPair Ts Pl)
  let old := TagDenial.old_finish_poly.comp ((fst U (encPair Ts Pl)).prod (ctx.snd'.snd'.prod ctx.fst'))
  let gate := covers_poly.comp (ctx.fst'.prod ctx.snd'.fst')
  let fresh := query_poly.comp ctx.snd'
  let next := terminal_poly.comp (gate.prod fresh)
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyRows×Plan) b=>some b) old next
    ((optionSome B).comp (snd (encPair U (encPair Ts Pl)) B))).of_enc_eq
  intro z
  cases h : TallyAffine.decideAffine (z.2.2.2,(TallyShadow.kept z.1 z.2.2.2 z.2.1).map (TallyShadow.shrink z.1 z.2.2.2)) <;>
    simp [finish,Function.comp_apply,h]

attribute [local irreducible] finish plan in
theorem solve_poly : ComputableInPolyTime (fun z : Nat×TallyState=>solve z.1 z.2) X O :=
  finish_poly.comp ((fst U S).prod ((snd U S).snd'.prod plan_poly))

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
theorem solve_bank_poly : ComputableInPolyTime solveBank (encPair XORSAT.encoding encBalances) O :=
  solve_mask_poly.comp Global.reduce_poly

#print axioms summarize_poly
#print axioms plan_poly
#print axioms terminal_poly
#print axioms solve_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagCover

