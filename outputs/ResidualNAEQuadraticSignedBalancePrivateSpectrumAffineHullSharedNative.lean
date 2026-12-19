import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSharedBank

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Shared

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyRow TallyState encTallyRow encTallyState encTallyRows)
open Global (MaskState encMaskState)
open Period (Mask)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open CanonicalResidual.PhaseJoin.AffineCoverLeaf (Query)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev M := encList N
private abbrev T := encTallyRow
private abbrev S := encTallyState
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev D := encList G
private abbrev R := encOption D
private abbrev Rs := encList R
private abbrev Q := encPair G D
private abbrev O := encOption B
private abbrev W := encPair G G
private abbrev P := encPair T W
private abbrev Ps := encList P
private abbrev Z := encPair U T
private abbrev X := encPair U S
private abbrev C := encPair G Ps
private abbrev F := encPair G (encPair G P)
private abbrev H := encPair G (encPair G Ps)

attribute [local irreducible] initial signed hull remainder in
theorem summary_poly : ComputableInPolyTime (fun p : Nat×TallyRow=>summary p.1 p.2) Z W := by
  let ctx := fst Z M
  let next := plan_poly.comp (ctx.fst'.prod (ctx.snd'.prod (snd Z M)))
  let empty := const (encIn:=Z) (encOut:=W) ([⟨[],true⟩],[])
  apply (optionElimWithInput
    (body:=fun (p : Nat×TallyRow) anchor=>(signed (hull p.1 p.2 anchor) anchor,remainder p.1 p.2 anchor))
    initial_poly empty next).of_enc_eq
  intro p
  cases h : initial p.1 p.2 <;> simp [summary,h]

attribute [local irreducible] summary in
theorem plans_poly : ComputableInPolyTime (fun p : Nat×TallyState=>plans p.1 p.2) X Ps := by
  let ctx := fst X T
  let r := snd X T
  let shape := summary_poly.comp (ctx.fst'.prod r)
  exact mapWithInput (f:=fun (p : Nat×TallyState) r=>(r,summary p.1 r))
    (snd U S).snd' (r.prod shape)

theorem background_poly : ComputableInPolyTime (fun p : Equations×Plans=>background p.1 p.2) C G := by
  let localRows := flatMapWithInput (encB:=E) (f:=fun (_ : Equations×Plans) (p : Plan)=>p.2.1)
    (snd G Ps) (snd C P).snd'.fst'
  exact listAppend' (fst G Ps) localRows

theorem homogeneous_poly : ComputableInPolyTime homogeneous G G :=
  map (Period.Learn.equation_poly.comp (encAffineEquation_vars_polyTime N (id' (encIn:=E))))

theorem relative_poly : ComputableInPolyTime (fun p : Equations×Plan=>relative p.1 p.2) (encPair G P) G :=
  AffineRelativeBasis.select_poly.comp ((homogeneous_poly.comp (fst G P)).prod (snd G P).snd'.snd')

attribute [local irreducible] AffineHull.denials AffineRelativeBasis.select in
theorem report_given_poly (k : Nat) : ComputableInPolyTime
    (fun p : Equations×Equations×Plan=>
      let q := AffineRelativeBasis.select p.2.1 p.2.2.2.2
      if q.length≤k then some (denials k p.2.2.1 p.1 q) else none) F R := by
  let ctx := snd G (encPair G P)
  let q := AffineRelativeBasis.select_poly.comp (ctx.fst'.prod ctx.snd'.snd'.snd')
  let stage := ctx.snd'.fst'.prod ((fst G (encPair G P)).prod q)
  let width := (snd T (encPair G G)).snd'
  let gate := unary_le' ((length_list E).comp width) (const k)
  let good := (optionSome D).comp (denials_poly k)
  apply ((gate.ite good (const (encOut:=R) none)).comp stage).of_enc_eq
  intro p
  by_cases h : (AffineRelativeBasis.select p.2.1 p.2.2.2.2).length≤k <;> simp [Function.comp_apply,h]

attribute [local irreducible] homogeneous AffineRelativeBasis.select AffineHull.denials in
theorem reports_poly (k : Nat) : ComputableInPolyTime (fun p : Equations×Plans=>reports k p.1 p.2) C Rs := by
  let stage := (fst G Ps).prod ((homogeneous_poly.comp (fst G Ps)).prod (snd G Ps))
  let ctx := fst H P
  let body := (report_given_poly k).comp (ctx.fst'.prod (ctx.snd'.fst'.prod (snd H P)))
  let run := mapWithInput (f:=fun (p : Equations×Equations×Plans) (e : Plan)=>
      let q := AffineRelativeBasis.select p.2.1 e.2.2
      if q.length≤k then some (denials k e.1 p.1 q) else none)
    (snd G (encPair G Ps)).snd' body
  exact (run.comp stage).of_enc_eq (fun _=>rfl)

attribute [local irreducible] reports Period.QuotientBank.terminal in
theorem terminal_poly (k : Nat) : ComputableInPolyTime (fun p : Equations×Plans=>terminal k p.1 p.2) C O := by
  let board := fst G Ps
  let live := XORSAT.computableInPolyTime_solve.comp board
  let packets := board.prod (reports_poly k)
  let gate := Period.QuotientBank.ready_poly.comp (snd G Rs)
  let query := Period.QuotientBank.query_poly
  let run := Period.QuotientBank.terminal_poly.comp ((gate.prod query).comp packets)
  apply (live.ite run (const (encOut:=O) (some false))).of_enc_eq
  intro p
  cases h : XORSAT.solve p.1 <;> simp [terminal,Function.comp_apply,h]

attribute [local irreducible] plans background terminal in
theorem solve_shared_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solveShared k p.1 p.2) X O := by
  let stage := (snd U S).fst'.prod plans_poly
  let gather := background_poly.prod (snd G Ps)
  exact (terminal_poly k).comp (gather.comp stage)

attribute [local irreducible] solveShared Period.QuotientBank.solve in
theorem solve_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solve k p.1 p.2) X O := by
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyState) b=>some b) (solve_shared_poly k)
    (Period.QuotientBank.solve_poly k) ((optionSome B).comp (snd X B))).of_enc_eq
  intro p
  cases h : solveShared k p.1 p.2 <;> simp [solve,h]

def solveMask (k : Nat) (s : MaskState) : Option Bool := solve k (TallyProject.budget s) (CombinedJoint.maskRun s)

theorem solve_mask_exact (k : Nat) (s : MaskState) (b : Bool) (hit : solveMask k s=some b) :
    b=true↔∃ a,Global.MaskModels s a :=
  (solve_exact k _ _ b (CombinedJoint.mask_run_valid s) hit).trans (CombinedJoint.mask_run_exact s)

attribute [local irreducible] solve CombinedJoint.maskRun in
theorem solve_mask_poly (k : Nat) : ComputableInPolyTime (solveMask k) encMaskState O :=
  (solve_poly k).comp (TallyProject.budget_poly.prod CombinedJoint.mask_run_poly)

def solveBank (k : Nat) (s : State) : Option Bool := solveMask k (Global.reduce s)

theorem solve_bank_exact (k : Nat) (s : State) (b : Bool) (hit : solveBank k s=some b) : b=true↔∃ a,Models s a :=
  (solve_mask_exact k (Global.reduce s) b hit).trans (Global.reduce_exact s)

attribute [local irreducible] solveMask Global.reduce in
theorem solve_bank_poly (k : Nat) : ComputableInPolyTime (solveBank k) (encPair XORSAT.encoding encBalances) O :=
  (solve_mask_poly k).comp Global.reduce_poly

#print axioms summary_poly
#print axioms background_poly
#print axioms report_given_poly
#print axioms reports_poly
#print axioms terminal_poly
#print axioms solve_shared_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Shared
