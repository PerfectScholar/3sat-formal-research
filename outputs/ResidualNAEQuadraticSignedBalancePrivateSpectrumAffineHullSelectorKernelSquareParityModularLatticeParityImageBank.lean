import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeParityImageNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Direction (TallyState encTallyState encVector)
open Global (MaskState encMaskState)
open Constraint (encBalances)
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

private abbrev Vs := encList encVector
private abbrev O := encOption encBool
private abbrev TS := encTallyState
private abbrev X := encPair U TS

def runQuotientOne (k : Nat) (vs : System) : Option Bool :=
  if integerRejectsOne vs then some false else Kernel.runSystem k vs

theorem run_quotient_one_eq (k : Nat) (vs : System) : runQuotientOne k vs=runQuotient k vs := by
  rw [runQuotientOne,integer_rejects_one_eq,runQuotient]

attribute [local irreducible] integerRejectsOne Kernel.runSystem in
theorem run_quotient_one_poly (k : Nat) : ComputableInPolyTime (runQuotientOne k) Vs O :=
  integer_rejects_one_poly.ite (const (some false)) (Kernel.run_poly k)

def runClosedOne (k : Nat) (vs : System) : Option Bool :=
  match ProductFeedback.fastClose vs with
  | none => some false
  | some g => runQuotientOne k (Saturation.quotient vs g)

theorem run_closed_one_eq (k : Nat) (vs : System) : runClosedOne k vs=runClosed k vs := by
  unfold runClosedOne runClosed
  cases ProductFeedback.fastClose vs <;> simp [run_quotient_one_eq]

attribute [local irreducible] ProductFeedback.fastClose runQuotientOne Saturation.quotient in
theorem run_closed_one_poly (k : Nat) : ComputableInPolyTime (runClosedOne k) Vs O := by
  apply (optionElimWithInput (body:=fun (vs : System) g=>runQuotientOne k (Saturation.quotient vs g))
    ProductFeedback.fast_close_poly (const (encOut:=O) (some false)) ((run_quotient_one_poly k).comp Saturation.quotient_poly)).of_enc_eq
  intro vs
  cases h : ProductFeedback.fastClose vs <;> simp [runClosedOne,h]

def runOne (k : Nat) (vs : System) : Option Bool :=
  if integerRejectsOne vs then some false else runClosedOne k vs

theorem run_one_eq (k : Nat) (vs : System) : runOne k vs=run k vs := by
  rw [runOne,integer_rejects_one_eq,run_closed_one_eq,run]

theorem run_one_exact (k : Nat) (vs : System) (b : Bool) (hit : runOne k vs=some b) :
    b=true↔∃ a,Satisfies vs a :=
  run_exact k vs b (by simpa [run_one_eq] using hit)

attribute [local irreducible] integerRejectsOne runClosedOne in
theorem run_one_poly (k : Nat) : ComputableInPolyTime (runOne k) Vs O :=
  integer_rejects_one_poly.ite (const (some false)) (run_closed_one_poly k)

def scanOne (k : Nat) (s : TallyState) : Option Bool := runOne k (Progression.directVectors s)

theorem scan_one_eq (k : Nat) (s : TallyState) : scanOne k s=scan k s := run_one_eq k _

theorem scan_one_poly (k : Nat) : ComputableInPolyTime (scanOne k) TS O :=
  (run_one_poly k).comp Progression.direct_vectors_poly

def solveStateOne (d k cap : Nat) (s : TallyState) : Option Bool :=
  (scanOne k s).orElse (fun _=>Precision.solve d k cap s)

theorem solve_state_one_eq (d k cap : Nat) (s : TallyState) : solveStateOne d k cap s=solveState d k cap s := by
  rw [solveStateOne,scan_one_eq,solveState]

attribute [local irreducible] Precision.solve scanOne in
theorem solve_state_one_poly (d k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solveStateOne d k p.1 p.2) X O := by
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyState) b=>some b)
    ((scan_one_poly k).comp (snd U TS)) (Precision.solve_poly d k) ((optionSome encBool).comp (snd X encBool))).of_enc_eq
  intro p
  cases h : scanOne k p.2 <;> simp [solveStateOne,h]

def solveMaskOne (d k : Nat) (s : MaskState) : Option Bool :=
  solveStateOne d k (TallyProject.budget s) (CombinedJoint.maskRun s)

theorem solve_mask_one_eq (d k : Nat) (s : MaskState) : solveMaskOne d k s=solveMask d k s :=
  solve_state_one_eq d k _ _

attribute [local irreducible] solveStateOne CombinedJoint.maskRun in
theorem solve_mask_one_poly (d k : Nat) : ComputableInPolyTime (solveMaskOne d k) encMaskState O :=
  (solve_state_one_poly d k).comp (TallyProject.budget_poly.prod CombinedJoint.mask_run_poly)

def solveBankOne (d k : Nat) (s : WidePortObstruction.ParityRow.PrivatePairs.Extract.State) : Option Bool :=
  solveMaskOne d k (Global.reduce s)

theorem solve_bank_one_eq (d k : Nat) (s : WidePortObstruction.ParityRow.PrivatePairs.Extract.State) :
    solveBankOne d k s=solveBank d k s := solve_mask_one_eq d k _

theorem solve_bank_one_exact (d k : Nat) (s : WidePortObstruction.ParityRow.PrivatePairs.Extract.State) (b : Bool)
    (hit : solveBankOne d k s=some b) :
    b=true↔∃ a,WidePortObstruction.ParityRow.PrivatePairs.Extract.Models s a :=
  solve_bank_exact d k s b (by simpa [solve_bank_one_eq] using hit)

attribute [local irreducible] solveMaskOne Global.reduce in
theorem solve_bank_one_poly (d k : Nat) : ComputableInPolyTime (solveBankOne d k) (encPair XORSAT.encoding encBalances) O :=
  (solve_mask_one_poly d k).comp Global.reduce_poly

theorem prior_gap_one_entry : runOne 0 ProductFeedback.Controls.oddGap=some false := by
  rw [run_one_eq,prior_gap_entry]

#print axioms run_quotient_one_eq
#print axioms run_quotient_one_poly
#print axioms run_closed_one_eq
#print axioms run_closed_one_poly
#print axioms run_one_exact
#print axioms run_one_poly
#print axioms solve_bank_one_eq
#print axioms solve_bank_one_exact
#print axioms solve_bank_one_poly
#print axioms prior_gap_one_entry

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

