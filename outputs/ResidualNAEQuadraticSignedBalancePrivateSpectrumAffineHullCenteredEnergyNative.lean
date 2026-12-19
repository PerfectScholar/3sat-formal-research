import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullCenteredSolve

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyRow TallyState encTallyRow encTallyState encVector)
open Global (MaskState encMaskState)
open Gram (Vector Weight)
open CanonicalResidual.PhaseJoin.AffineRows (Equations encEqn)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev M := encList N
private abbrev T := encTallyRow
private abbrev S := encTallyState
private abbrev G := XORSAT.encoding
private abbrev P := encPlan
private abbrev R := encPair T P
private abbrev Rs := encList R
private abbrev V := encVector
private abbrev W := encPair N I
private abbrev C := encCoupling
private abbrev Cs := encList C
private abbrev E := encEnergy
private abbrev O := encOption B
private abbrev X := encPair U S
private abbrev A := encPair N R
private abbrev J := encPair N Rs
private abbrev K := encPair G Rs

theorem reports_poly : ComputableInPolyTime (fun p : Nat×TallyState=>reports p.1 p.2) X Rs := by
  let ctx := fst X T
  let r := snd X T
  let body := profile_poly.comp (ctx.fst'.prod r)
  exact mapWithInput (f:=fun (p : Nat×TallyState) r=>(r,profile p.1 r)) (snd U S).snd' (r.prod body)

theorem names_poly : ComputableInPolyTime names Rs M :=
  flatMapWithInput (encB:=N) (f:=fun (_ : Reports) (p : Report)=>TallyProject.names p.1.1)
    id' (TallyProject.names_poly.comp (snd Rs R).fst'.fst')

theorem origin_poly : ComputableInPolyTime origin Rs N := binary_add' (binary_sum.comp names_poly) (const 1)

theorem shifted_poly : ComputableInPolyTime (fun p : Nat×Report=>shifted p.1 p.2.1 p.2.2) A V := by
  let row := (snd N R).fst'.fst'
  let scale := map ((fst N I).prod (intBin_mul' (const 2) (snd N I)))
  let h := fst N R
  let c := (snd N R).snd'.snd'.fst'
  let key := h.prod (intBin_neg.comp c)
  exact listAppend' (scale.comp row) (cons' key (const (encOut:=V) []))

attribute [local irreducible] shifted Gram.interactions signedValue in
theorem edges_poly : ComputableInPolyTime (fun p : Nat×Report=>edges p.1 p.2) A Cs := by
  let data := Gram.interactions_poly.comp shifted_poly
  let ctx := fst A C
  let row := snd A C
  let neg := ctx.snd'.snd'.fst'
  let value := signed_value_poly.comp (neg.prod row.snd')
  exact mapWithInput (f:=fun (p : Nat×Report) (e : Coupling)=>(e.1,signedValue (negative p.2.2) e.2))
    data (row.fst'.prod value)

theorem diag_poly : ComputableInPolyTime (fun p : Nat×Report=>diag p.1 p.2) A I :=
  signed_value_poly.comp ((snd N R).snd'.fst'.prod (Gram.diagonal_poly.comp shifted_poly))

theorem total_diag_poly : ComputableInPolyTime (fun p : Nat×Reports=>totalDiag p.1 p.2) J I := by
  let args := (fst J R).fst'.prod (snd J R)
  exact intBin_sum.comp (mapWithInput (f:=fun (p : Nat×Reports) e=>diag p.1 e) (snd N Rs) (diag_poly.comp args))

theorem total_edges_poly : ComputableInPolyTime (fun p : Nat×Reports=>totalEdges p.1 p.2) J Cs := by
  let args := (fst J R).fst'.prod (snd J R)
  exact flatMapWithInput (encB:=C) (f:=fun (p : Nat×Reports) e=>edges p.1 e) (snd N Rs) (edges_poly.comp args)

theorem total_limit_poly : ComputableInPolyTime totalLimit Rs I :=
  intBin_sum.comp (map (snd T P).snd'.snd'.fst')

theorem raw_poly : ComputableInPolyTime raw Rs E := by
  let data := origin_poly.prod (id' (encIn:=Rs))
  let target := intBin_sub' (total_limit_poly.comp (snd N Rs)) total_diag_poly
  exact (target.prod total_edges_poly).comp data

theorem compiled_poly : ComputableInPolyTime compiled Rs E := CliqueBalance.Recover.normalize_poly.comp raw_poly

attribute [local irreducible] compiled CliqueBalance.fast SignedBalanceAffineFeedbackDirect.unified in
theorem energy_poly (k : Nat) : ComputableInPolyTime (energy k) Rs O := by
  let a := CliqueBalance.fast_poly
  let b := SignedBalanceAffineFeedbackDirect.unified_poly k
  exact (CliqueBalance.Recover.FourBoundary.or_else_poly a b).comp compiled_poly

theorem live_reports_poly : ComputableInPolyTime (fun ps : Reports=>ps.all (fun p=>live p.2)) Rs B :=
  allWithInput (test:=fun (_ : Reports) (p : Report)=>live p.2) id' (snd Rs R).snd'.snd'.snd'.snd'.snd'

theorem tight_reports_poly : ComputableInPolyTime (fun ps : Reports=>ps.all (fun p=>tight p.2)) Rs B :=
  allWithInput (test:=fun (_ : Reports) (p : Report)=>tight p.2) id' (snd Rs R).snd'.snd'.snd'.snd'.fst'

attribute [local irreducible] live tight energy in
theorem decide_reports_poly (k : Nat) : ComputableInPolyTime (fun p : Equations×Reports=>decideReports k p.1 p.2) K O := by
  let gate := live_reports_poly.comp (snd G Rs)
  let good := bool_and' ((listIsEmpty' encEqn).comp (fst G Rs)) (tight_reports_poly.comp (snd G Rs))
  let ctx := fst K B
  let yes := (good.comp ctx).ite (const (encOut:=O) (some true)) (const none)
  let answer := (snd K B).ite yes (const (some false))
  let result := (energy_poly k).comp (snd G Rs)
  have branch := optionElimWithInput (body:=fun (p : Equations×Reports) b=>
    if b then if p.1.isEmpty && p.2.all (fun q=>tight q.2) then some true else none else some false)
    result (const (encOut:=O) none) answer
  apply (gate.ite branch (const (some false))).of_enc_eq
  intro p
  cases h : p.2.all (fun q=>live q.2) with
  | false => simp [decideReports,h,Function.comp_apply]
  | true =>
    cases e : energy k p.2 with
    | none => simp [decideReports,h,e,Function.comp_apply]
    | some b => cases b <;> simp [decideReports,h,e,Function.comp_apply]

theorem solve_centered_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solveCentered k p.1 p.2) X O :=
  (decide_reports_poly k).comp ((snd U S).fst'.prod reports_poly)

attribute [local irreducible] solveCentered Move.solve in
theorem solve_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solve k p.1 p.2) X O := by
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyState) b=>some b) (solve_centered_poly k)
    (Move.solve_poly k) ((optionSome B).comp (snd X B))).of_enc_eq
  intro p
  cases h : solveCentered k p.1 p.2 <;> simp [solve,h]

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

#print axioms reports_poly
#print axioms shifted_poly
#print axioms raw_poly
#print axioms compiled_poly
#print axioms decide_reports_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered
