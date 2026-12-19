import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyState encTallyState encVector)
open Global (MaskState encMaskState)
open TallyBank (ValidState)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 2100000

def runSystem (k : Nat) (vs : System) : Option Bool :=
  match close vs with
  | none=>some false
  | some reduced=>Kernel.runSystem k reduced

theorem run_exact (k : Nat) (vs : System) (b : Bool) (hit : runSystem k vs=some b) :
    b=true↔∃ a,Satisfies vs a := by
  have exactClose := close_exact vs
  cases hc : close vs with
  | none =>
    have eq : b=false := by simpa [runSystem,hc] using hit.symm
    subst b
    rw [hc] at exactClose
    exact iff_of_false (by decide) (fun live=>exactClose.mpr live)
  | some reduced =>
    have reducedHit : Kernel.runSystem k reduced=some b := by simpa [runSystem,hc] using hit
    rw [hc] at exactClose
    exact (Kernel.run_exact k reduced b reducedHit).trans exactClose

private abbrev U := encUnary
private abbrev B := encBool
private abbrev O := encOption B
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev S := encTallyState
private abbrev X := encPair U S

attribute [local irreducible] close Kernel.runSystem in
theorem run_poly (k : Nat) : ComputableInPolyTime (runSystem k) Vs O := by
  apply (optionElimWithInput (body:=fun (_ : System) reduced=>Kernel.runSystem k reduced)
    close_poly (const (encOut:=O) (some false)) ((Kernel.run_poly k).comp (snd Vs Vs))).of_enc_eq
  intro vs
  cases h : close vs <;> simp [runSystem,h]

def scan (k : Nat) (s : TallyState) : Option Bool := runSystem k (Progression.directVectors s)

theorem scan_exact (k : Nat) (s : TallyState) (b : Bool) (hit : scan k s=some b) :
    b=true↔∃ a,Direction.Models s a := by
  have eq := run_exact k _ b hit
  rw [Progression.direct_vectors_exact] at eq
  exact eq.trans (Progression.vectors_exact s)

theorem scan_poly (k : Nat) : ComputableInPolyTime (scan k) S O :=
  (run_poly k).comp Progression.direct_vectors_poly

def solve (d k cap : Nat) (s : TallyState) : Option Bool :=
  (scan k s).orElse (fun _=>Feedback.solve d k cap s)

theorem solve_exact (d k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool)
    (hit : solve d k cap s=some b) : b=true↔∃ a,Direction.Models s a := by
  cases h : scan k s with
  | none => exact Feedback.solve_exact d k cap s valid b (by simpa [solve,h] using hit)
  | some c =>
    have eq : c=b := by simpa [solve,h] using hit
    subst c
    exact scan_exact k s b h

attribute [local irreducible] Feedback.solve scan in
theorem solve_poly (d k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solve d k p.1 p.2) X O := by
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyState) b=>some b)
    ((scan_poly k).comp (snd U S)) (Feedback.solve_poly d k) ((optionSome B).comp (snd X B))).of_enc_eq
  intro p
  cases h : scan k p.2 <;> simp [solve,h]

def solveMask (d k : Nat) (s : MaskState) : Option Bool := solve d k (TallyProject.budget s) (CombinedJoint.maskRun s)

theorem solve_mask_exact (d k : Nat) (s : MaskState) (b : Bool) (hit : solveMask d k s=some b) :
    b=true↔∃ a,Global.MaskModels s a :=
  (solve_exact d k _ _ (CombinedJoint.mask_run_valid s) b hit).trans (CombinedJoint.mask_run_exact s)

attribute [local irreducible] solve CombinedJoint.maskRun in
theorem solve_mask_poly (d k : Nat) : ComputableInPolyTime (solveMask d k) encMaskState O :=
  (solve_poly d k).comp (TallyProject.budget_poly.prod CombinedJoint.mask_run_poly)

def solveBank (d k : Nat) (s : State) : Option Bool := solveMask d k (Global.reduce s)

theorem solve_bank_exact (d k : Nat) (s : State) (b : Bool) (hit : solveBank d k s=some b) :
    b=true↔∃ a,Models s a :=
  (solve_mask_exact d k (Global.reduce s) b hit).trans (Global.reduce_exact s)

attribute [local irreducible] solveMask Global.reduce in
theorem solve_bank_poly (d k : Nat) : ComputableInPolyTime (solveBank d k) (encPair XORSAT.encoding encBalances) O :=
  (solve_mask_poly d k).comp Global.reduce_poly

#print axioms run_exact
#print axioms run_poly
#print axioms scan_exact
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity

