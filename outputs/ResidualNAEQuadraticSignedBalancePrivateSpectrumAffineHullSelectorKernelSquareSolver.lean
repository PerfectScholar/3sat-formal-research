import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyState encTallyState)
open Global (MaskState encMaskState)
open TallyBank (ValidState)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 2000000

private abbrev U := encUnary
private abbrev B := encBool
private abbrev O := encOption B
private abbrev S := encTallyState
private abbrev X := encPair U S

def scan (d : Nat) (s : TallyState) : Option Bool := search d (Progression.directVectors s)

theorem scan_exact (d : Nat) (s : TallyState) (b : Bool) (hit : scan d s=some b) :
    b=true↔∃ a,Direction.Models s a := by
  have eq := search_exact d _ b hit
  rw [Progression.direct_vectors_exact] at eq
  exact eq.trans (Progression.vectors_exact s)

theorem scan_poly (d : Nat) : ComputableInPolyTime (scan d) S O :=
  (search_poly d).comp Progression.direct_vectors_poly

def solve (d k cap : Nat) (s : TallyState) : Option Bool :=
  (scan d s).orElse (fun _=>Kernel.solve k cap s)

theorem solve_exact (d k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool)
    (hit : solve d k cap s=some b) : b=true↔∃ a,Direction.Models s a := by
  cases h : scan d s with
  | none => exact Kernel.solve_exact k cap s valid b (by simpa [solve,h] using hit)
  | some c =>
    have eq : c=b := by simpa [solve,h] using hit
    subst c
    exact scan_exact d s b h

attribute [local irreducible] Kernel.solve scan in
theorem solve_poly (d k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solve d k p.1 p.2) X O := by
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyState) b=>some b)
    ((scan_poly d).comp (snd U S)) (Kernel.solve_poly k) ((optionSome B).comp (snd X B))).of_enc_eq
  intro p
  cases h : scan d p.2 <;> simp [solve,h]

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

#print axioms scan_exact
#print axioms scan_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square

