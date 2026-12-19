import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodQuotientBank

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.QuotientBank

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyRow TallyState encTallyRow encTallyState encTallyRows)
open Global (MaskState encMaskState)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open CanonicalResidual.PhaseJoin.AffineCoverLeaf (Query)
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev B := encBool
private abbrev T := encTallyRow
private abbrev S := encTallyState
private abbrev G := XORSAT.encoding
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev R := encOption D
private abbrev Rs := encList R
private abbrev C := encCNF
private abbrev X := encPair U S
private abbrev O := encOption B

theorem reports_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>reports k p.1 p.2) X Rs := by
  let cap := (fst X T).fst'
  let row := snd X T
  let body := (QuotientRow.compile_poly k).comp (cap.prod row)
  exact mapWithInput (f:=fun (p : Nat×TallyState) r=>QuotientRow.compile k p.1 r) (snd U S).snd' body

theorem ready_poly : ComputableInPolyTime ready Rs B := by
  exact allWithInput (test:=fun (_ : Reports) o=>o.isSome) id' (optionIsSome (snd Rs R))

theorem payload_poly : ComputableInPolyTime payload Rs D := by
  let value := optionGetDWithInput (id' (encIn:=R)) (const (encOut:=D) [])
  exact flatMapWithInput (encB:=G) (f:=fun (_ : Reports) o=>o.getD []) id' (value.comp (snd Rs R))

theorem query_poly : ComputableInPolyTime (fun p : Equations×Reports=>query p.1 p.2) (encPair G Rs) Q :=
  (fst G Rs).prod (payload_poly.comp (snd G Rs))

attribute [local irreducible] AffineCoverSlackHull.Closure.run in
theorem checked_poly : ComputableInPolyTime (fun p : Bool×Query=>checked p.1 p.2) (encPair B Q) O := by
  let ctx := fst (encPair B Q) B
  let b := snd (encPair B Q) B
  let answer := b.ite (ctx.fst'.ite (const (encOut:=O) (some true)) (const none)) (const (some false))
  let first := AffineCoverSlackHull.Closure.run_poly.comp (snd B Q)
  apply (optionElimWithInput (body:=fun (p : Bool×Query) b=>if b then if p.1 then some true else none else some false)
    first (const (encOut:=O) none) answer).of_enc_eq
  intro p
  cases h : AffineCoverSlackHull.Closure.run p.2 with
  | none => simp [checked,h,Function.comp_apply]
  | some b => cases b <;> simp [checked,h,Function.comp_apply]

attribute [local irreducible] checked TagBasis.decideCompiled in
theorem terminal_poly : ComputableInPolyTime (fun p : Bool×Query=>terminal p.1 p.2) (encPair B Q) O := by
  let stage := (fst B Q).prod (Readings.assemble_poly.comp (snd B Q))
  let first := TagBasis.decide_compiled_poly.comp stage
  apply (optionElimWithInput (body:=fun (_ : Bool×Query) b=>some b) first checked_poly
    ((optionSome B).comp (snd (encPair B Q) B))).of_enc_eq
  intro p
  cases h : TagBasis.decideCompiled p.1 (Readings.assemble p.2.1 p.2.2) <;> simp [terminal,Function.comp_apply,h]

attribute [local irreducible] TagBasis.solve reports terminal in
theorem solve_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solve k p.1 p.2) X O := by
  let data := (snd U S).fst'.prod (reports_poly k)
  let stage := ((ready_poly.comp (snd G Rs)).prod query_poly).comp data
  let fallback := terminal_poly.comp stage
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyState) b=>some b) TagBasis.solve_poly fallback
    ((optionSome B).comp (snd X B))).of_enc_eq
  intro p
  cases h : TagBasis.solve p.1 p.2 <;> simp [solve,Function.comp_apply,h]

def solveMask (k : Nat) (s : MaskState) : Option Bool := solve k (TallyProject.budget s) (CombinedJoint.maskRun s)

theorem solve_mask_exact (k : Nat) (s : MaskState) (b : Bool) (hit : solveMask k s=some b) : b=true↔∃ a,Global.MaskModels s a :=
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

#print axioms reports_poly
#print axioms query_poly
#print axioms terminal_poly
#print axioms solve_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.QuotientBank

