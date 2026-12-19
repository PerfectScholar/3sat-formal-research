import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityEchelonFeedback
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityEchelonNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Echelon

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Direction (TallyState encTallyState encVector)
open Global (MaskState encMaskState)
open TallyBank (ValidState)
open Constraint (encBalances)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev U := encUnary
private abbrev B := encBool
private abbrev O := encOption B
private abbrev G := XORSAT.encoding
private abbrev R := encOption G
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev S := encTallyState
private abbrev X := encPair U S

attribute [local irreducible] rows Saturation.normalize rowRows in
theorem new_rows_poly : ComputableInPolyTime newRows Vs G :=
  Saturation.normalize_poly.comp (names_poly.prod (row_rows_poly.comp rows_poly))

attribute [local irreducible] Saturation.initial Saturation.extend newRows in
theorem initial_poly : ComputableInPolyTime initial Vs G :=
  Saturation.extend_poly.comp (Saturation.initial_poly.prod new_rows_poly)

theorem reachable_size (vs : System) (n : Nat) :
    (R ((Saturation.tick vs)^[n] (some (initial vs)))).length ≤ Saturation.storage (Ns (names vs)).length := by
  have valid := Saturation.iterate_valid vs (some (initial vs)) n (initial_invariant vs)
  cases h : (Saturation.tick vs)^[n] (some (initial vs)) with
  | none => simp [encOption_none,Saturation.storage]
  | some g =>
    rw [encOption_some,List.length_cons]
    rw [h] at valid
    exact Saturation.board_size vs g valid

private theorem storage_poly : PolyBounded (fun vs : System=>(Vs vs).length)
    (fun vs=>Saturation.storage (Ns (names vs)).length) := by
  unfold Saturation.storage Saturation.rowCap
  have n := names_poly.polyBounded_length
  let r := ((PolyBounded.const 2).mul (n.mul (((PolyBounded.const 2).mul n).add (.const 1)))).add (.const 2)
  exact (((n.add (.const 1)).mul (((PolyBounded.const 2).mul r).add (.const 1))).add (.const 1))

attribute [local irreducible] initial Saturation.tick names in
theorem close_poly : ComputableInPolyTime close Vs R :=
  ComputableInPolyTime.iterateWith (step:=fun vs state=>Saturation.tick vs state) (id' (encIn:=Vs))
    (unary_add' ((length_list N).comp names_poly) (const 2)) ((optionSome G).comp initial_poly)
    Saturation.tick_poly storage_poly (fun vs n _=>reachable_size vs n)

attribute [local irreducible] close Kernel.runSystem Saturation.quotient in
theorem run_poly (k : Nat) : ComputableInPolyTime (runSystem k) Vs O := by
  apply (optionElimWithInput (body:=fun (vs : System) g=>Kernel.runSystem k (Saturation.quotient vs g))
    close_poly (const (encOut:=O) (some false)) ((Kernel.run_poly k).comp Saturation.quotient_poly)).of_enc_eq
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
  (scan k s).orElse (fun _=>Saturation.solve d k cap s)

theorem solve_exact (d k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool)
    (hit : solve d k cap s=some b) : b=true↔∃ a,Direction.Models s a := by
  cases h : scan k s with
  | none => exact Saturation.solve_exact d k cap s valid b (by simpa [solve,h] using hit)
  | some c =>
    have eq : c=b := by simpa [solve,h] using hit
    subst c
    exact scan_exact k s b h

attribute [local irreducible] Saturation.solve scan in
theorem solve_poly (d k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solve d k p.1 p.2) X O := by
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyState) b=>some b)
    ((scan_poly k).comp (snd U S)) (Saturation.solve_poly d k) ((optionSome B).comp (snd X B))).of_enc_eq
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

#print axioms new_rows_poly
#print axioms initial_poly
#print axioms reachable_size
#print axioms close_poly
#print axioms run_poly
#print axioms scan_exact
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Echelon

