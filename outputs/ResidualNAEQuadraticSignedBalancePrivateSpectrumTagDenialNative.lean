import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagDenial

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagDenial

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyRow TallyRows TallyState encTallyRow encTallyRows encTallyState)
open Global (MaskState encMaskState)
open CanonicalResidual.PhaseJoin.AffineRows (Equations encEqn)
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)
open CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
open JointShadow (Tags)
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encPair B B
private abbrev Ks := encList K
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev S := encTallyState
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev R := encPair T (encPair T Ks)
private abbrev Rs := encList R
private abbrev D := encList G
private abbrev C := encCNF
private abbrev Q := encPair G C
private abbrev X := encPair U S
private abbrev O := encOption B
private abbrev A := encPair U (encPair G Ts)
private abbrev Z := encPair U (encPair Ts (encPair Rs G))

theorem deny_poly : ComputableInPolyTime (fun z : Report×Tags=>deny z.1 z.2) (encPair R K) G := by
  let p := fst R K
  let b := snd R K
  let e1 := TallyAffine.equation_poly.comp (p.fst'.fst'.prod b.fst')
  let e2 := TallyAffine.equation_poly.comp (p.snd'.fst'.fst'.prod b.snd')
  exact cons' e1 (cons' e2 (const []))

theorem absent_poly : ComputableInPolyTime (fun z : Equations×Report=>absent z.1 z.2) (encPair G R) Ks := by
  let check := bool_not.comp (contains (fst Ks K) (snd Ks K))
  have f : ComputableInPolyTime (fun img : List Tags=>allTags.filter fun b=> !img.contains b) Ks Ks :=
    filterWithInput (test:=fun (img : List Tags) b=> !img.contains b) (const (encOut:=Ks) allTags) check
  exact f.comp TagClosure.filtered_poly

attribute [local irreducible] absent deny in
theorem denials_of_poly : ComputableInPolyTime (fun z : Equations×Report=>denialsOf z.1 z.2) (encPair G R) D :=
  mapWithInput (f:=fun (z : Equations×Report) b=>deny z.2 b) absent_poly
    (deny_poly.comp ((fst (encPair G R) K).snd'.prod (snd (encPair G R) K)))

attribute [local irreducible] denialsOf in
theorem denials_poly : ComputableInPolyTime (fun z : Equations×Reports=>denials z.1 z.2) (encPair G Rs) D := by
  have body : ComputableInPolyTime (fun z : (Equations×Reports)×Report=>denialsOf z.1.1 z.2)
      (encPair (encPair G Rs) R) D :=
    denials_of_poly.comp ((fst (encPair G Rs) R).fst'.prod (snd (encPair G Rs) R))
  exact flatMapWithInput (encB:=G) (f:=fun (z : Equations×Reports) p=>denialsOf z.1 p) (snd G Rs) body

attribute [local irreducible] denials in
theorem query_poly : ComputableInPolyTime (fun z : Equations×Reports=>query z.1 z.2) (encPair G Rs) Q :=
  Readings.assemble_poly.comp ((fst G Rs).prod denials_poly)

theorem binary_check_poly : ComputableInPolyTime (fun z : Equations×Reports=>binaryCheck z.1 z.2) (encPair G Rs) B :=
  TwoSAT.computableInPolyTime_solve.comp query_poly.snd'

attribute [local irreducible] TagClosure.reports TagClosure.preparedClose TallyShadow.shadow in
theorem data_poly : ComputableInPolyTime (fun z : Nat×TallyState=>data z.1 z.2) X (encPair Rs G) :=
  ((fst Rs G).prod TagClosure.prepared_close_poly.fst').comp (TagClosure.reports_poly.prod TallyShadow.shadow_poly)

theorem old_finish_poly : ComputableInPolyTime (fun q : Nat×Equations×TallyRows=>
    TallyAffine.decideAffine (q.2.1,(TallyShadow.kept q.1 q.2.1 q.2.2).map (TallyShadow.shrink q.1 q.2.1))) A O := by
  let src := fst A T
  let row := snd A T
  let args := src.fst'.prod (src.snd'.fst'.prod row)
  let keep := filterWithInput (test:=fun (q : Nat×Equations×TallyRows) r=> !TallyShadow.universal q.1 q.2.1 r)
    (snd U (encPair G Ts)).snd' (bool_not.comp (TallyShadow.universal_poly.comp args))
  let out := mapWithInput (f:=fun (q : Nat×Equations×TallyRows) r=>TallyShadow.shrink q.1 q.2.1 r) keep (TallyShadow.shrink_poly.comp args)
  exact TallyAffine.decide_affine_poly.comp ((snd U (encPair G Ts)).fst'.prod out)

attribute [local irreducible] binaryCheck TallyAffine.decideAffine TallyShadow.kept TallyShadow.shrink in
theorem finish_poly : ComputableInPolyTime (fun z : Nat×TallyRows×Reports×Equations=>finish z.1 z.2.2.1 z.2.2.2 z.2.1) Z O := by
  let q := snd U (encPair Ts (encPair Rs G))
  let old := old_finish_poly.comp ((fst U (encPair Ts (encPair Rs G))).prod (q.snd'.snd'.prod q.fst'))
  let check := binary_check_poly.comp (q.snd'.snd'.prod q.snd'.fst')
  let fallback := check.ite (const (encOut:=O) none) (const (some false))
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyRows×Reports×Equations) b=>some b) old fallback
    ((optionSome B).comp (snd Z B))).of_enc_eq
  intro z
  cases h : TallyAffine.decideAffine (z.2.2.2,(TallyShadow.kept z.1 z.2.2.2 z.2.1).map (TallyShadow.shrink z.1 z.2.2.2)) <;>
    simp [finish,Function.comp_apply,h]

attribute [local irreducible] data finish in
theorem solve_poly : ComputableInPolyTime (fun z : Nat×TallyState=>solve z.1 z.2) X O :=
  finish_poly.comp ((fst U S).prod ((snd U S).snd'.prod data_poly))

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

#print axioms denials_poly
#print axioms query_poly
#print axioms binary_check_poly
#print axioms solve_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TagDenial

