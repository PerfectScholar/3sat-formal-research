import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Direction (TallyState encTallyState encVector)
open Global (MaskState encMaskState)
open TallyBank (ValidState)
open Constraint (encBalances)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (Models)
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

private abbrev Vs := encList encVector
private abbrev O := encOption encBool
private abbrev TS := encTallyState
private abbrev X := encPair U TS

def runQuotient (k : Nat) (vs : System) : Option Bool :=
  if integerRejects vs then some false else Kernel.runSystem k vs

theorem run_quotient_exact (k : Nat) (vs : System) (b : Bool) (hit : runQuotient k vs=some b) :
    b=true↔∃ a,Satisfies vs a := by
  by_cases h : integerRejects vs=true
  · have eq : b=false := by simpa [runQuotient,h] using hit.symm
    subst b
    exact iff_of_false (by decide) (integer_rejects_sound vs h)
  · exact Kernel.run_exact k vs b (by simpa [runQuotient,h] using hit)

attribute [local irreducible] integerRejects Kernel.runSystem in
theorem run_quotient_poly (k : Nat) : ComputableInPolyTime (runQuotient k) Vs O :=
  integer_rejects_poly.ite (const (some false)) (Kernel.run_poly k)

def runClosed (k : Nat) (vs : System) : Option Bool :=
  match ProductFeedback.fastClose vs with
  | none => some false
  | some g => runQuotient k (Saturation.quotient vs g)

theorem run_closed_exact (k : Nat) (vs : System) (b : Bool) (hit : runClosed k vs=some b) :
    b=true↔∃ a,Satisfies vs a := by
  have inv := ProductFeedback.close_valid vs
  rw [←ProductFeedback.fast_close_eq] at inv
  cases h : ProductFeedback.fastClose vs with
  | none =>
    rw [h] at inv
    have eq : b=false := by simpa [runClosed,h] using hit.symm
    subst b
    exact iff_of_false (by decide) inv
  | some g =>
    rw [h] at inv
    have result : runQuotient k (Saturation.quotient vs g)=some b := by simpa [runClosed,h] using hit
    exact (run_quotient_exact k _ b result).trans (Saturation.quotient_exact vs g inv.1)

attribute [local irreducible] ProductFeedback.fastClose runQuotient Saturation.quotient in
theorem run_closed_poly (k : Nat) : ComputableInPolyTime (runClosed k) Vs O := by
  apply (optionElimWithInput (body:=fun (vs : System) g=>runQuotient k (Saturation.quotient vs g))
    ProductFeedback.fast_close_poly (const (encOut:=O) (some false)) ((run_quotient_poly k).comp Saturation.quotient_poly)).of_enc_eq
  intro vs
  cases h : ProductFeedback.fastClose vs <;> simp [runClosed,h]

def run (k : Nat) (vs : System) : Option Bool :=
  if integerRejects vs then some false else runClosed k vs

theorem run_exact (k : Nat) (vs : System) (b : Bool) (hit : run k vs=some b) :
    b=true↔∃ a,Satisfies vs a := by
  by_cases h : integerRejects vs=true
  · have eq : b=false := by simpa [run,h] using hit.symm
    subst b
    exact iff_of_false (by decide) (integer_rejects_sound vs h)
  · exact run_closed_exact k vs b (by simpa [run,h] using hit)

attribute [local irreducible] integerRejects runClosed in
theorem run_poly (k : Nat) : ComputableInPolyTime (run k) Vs O :=
  integer_rejects_poly.ite (const (some false)) (run_closed_poly k)

def scan (k : Nat) (s : TallyState) : Option Bool := run k (Progression.directVectors s)

theorem scan_exact (k : Nat) (s : TallyState) (b : Bool) (hit : scan k s=some b) :
    b=true↔∃ a,Direction.Models s a := by
  have eq := run_exact k _ b hit
  rw [Progression.direct_vectors_exact] at eq
  exact eq.trans (Progression.vectors_exact s)

theorem scan_poly (k : Nat) : ComputableInPolyTime (scan k) TS O :=
  (run_poly k).comp Progression.direct_vectors_poly

def solveState (d k cap : Nat) (s : TallyState) : Option Bool :=
  (scan k s).orElse (fun _=>Precision.solve d k cap s)

theorem solve_state_exact (d k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool)
    (hit : solveState d k cap s=some b) : b=true↔∃ a,Direction.Models s a := by
  cases h : scan k s with
  | none => exact Precision.solve_exact d k cap s valid b (by simpa [solveState,h] using hit)
  | some c =>
    have eq : c=b := by simpa [solveState,h] using hit
    subst c
    exact scan_exact k s b h

attribute [local irreducible] Precision.solve scan in
theorem solve_state_poly (d k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solveState d k p.1 p.2) X O := by
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyState) b=>some b)
    ((scan_poly k).comp (snd U TS)) (Precision.solve_poly d k) ((optionSome encBool).comp (snd X encBool))).of_enc_eq
  intro p
  cases h : scan k p.2 <;> simp [solveState,h]

def solveMask (d k : Nat) (s : MaskState) : Option Bool :=
  solveState d k (TallyProject.budget s) (CombinedJoint.maskRun s)

theorem solve_mask_exact (d k : Nat) (s : MaskState) (b : Bool) (hit : solveMask d k s=some b) :
    b=true↔∃ a,Global.MaskModels s a :=
  (solve_state_exact d k _ _ (CombinedJoint.mask_run_valid s) b hit).trans (CombinedJoint.mask_run_exact s)

attribute [local irreducible] solveState CombinedJoint.maskRun in
theorem solve_mask_poly (d k : Nat) : ComputableInPolyTime (solveMask d k) encMaskState O :=
  (solve_state_poly d k).comp (TallyProject.budget_poly.prod CombinedJoint.mask_run_poly)

def solveBank (d k : Nat) (s : WidePortObstruction.ParityRow.PrivatePairs.Extract.State) : Option Bool :=
  solveMask d k (Global.reduce s)

theorem solve_bank_exact (d k : Nat) (s : WidePortObstruction.ParityRow.PrivatePairs.Extract.State) (b : Bool) (hit : solveBank d k s=some b) :
    b=true↔∃ a,WidePortObstruction.ParityRow.PrivatePairs.Extract.Models s a :=
  (solve_mask_exact d k (Global.reduce s) b hit).trans (Global.reduce_exact s)

attribute [local irreducible] solveMask Global.reduce in
theorem solve_bank_poly (d k : Nat) : ComputableInPolyTime (solveBank d k) (encPair XORSAT.encoding encBalances) O :=
  (solve_mask_poly d k).comp Global.reduce_poly

set_option maxHeartbeats 8000000 in
theorem prior_gap_entry : run 0 ProductFeedback.Controls.oddGap=some false := by
  rw [run,prior_gap_automatic]
  rfl

#print axioms run_quotient_exact
#print axioms run_quotient_poly
#print axioms run_closed_exact
#print axioms run_closed_poly
#print axioms run_exact
#print axioms run_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly
#print axioms prior_gap_entry

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

