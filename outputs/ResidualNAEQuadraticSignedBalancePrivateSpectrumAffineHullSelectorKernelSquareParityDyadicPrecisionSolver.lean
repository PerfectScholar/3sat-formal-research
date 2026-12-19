import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicPrecisionSource
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicPrecisionCapture

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Precision

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Direction (TallyState encTallyState encVector)
open Global (MaskState encMaskState)
open TallyBank (ValidState)
open Constraint (encBalances)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open Gram (Vector)
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev Ns := encList N
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev RO := encOption G
private abbrev BO := encOption B
private abbrev TS := encTallyState
private abbrev X := encPair U TS
private abbrev H := encPair Ns V

theorem dense_poly : ComputableInPolyTime (fun p : List Nat×Vector=>dense p.1 p.2) H Is := by
  let row := (fst H N).snd'
  let x := snd H N
  exact mapWithInput (f:=fun (p : List Nat×Vector) x=>JointReach.coeffAt p.2 x)
    (fst Ns V) (JointReach.coeff_poly.comp (row.prod x))

attribute [local irreducible] dense in
theorem compile_row_poly : ComputableInPolyTime (fun p : List Nat×Vector=>compileRow p.1 p.2) H R := by
  let total := intBin_sum.comp dense_poly
  let even := beq (intBin_mod' total (const 2)) (const 0)
  let row := dense_poly.prod (intBin_div' total (const 2))
  exact (even.ite row (const (encOut:=R) ([],1))).of_enc_eq (fun p=>by simp [compileRow])

attribute [local irreducible] compileRow in
theorem compile_poly : ComputableInPolyTime compile Vs Rs := by
  let ns := names_poly.comp (fst Vs V)
  let v := snd Vs V
  exact mapWithInput (f:=fun (vs : System) v=>compileRow (names vs) v) id' (compile_row_poly.comp (ns.prod v))

private theorem getD_binary_poly : ComputableInPolyTime (fun p : List Nat×Nat=>p.1.getD p.2 0) (encPair Ns N) N := by
  let xs := fst Ns N
  let key := snd Ns N
  let length := (length_list N).comp xs
  let clipped := binary_to_unary_bounded (binary_min' key (unary_to_binary.comp length)) length
    (fun p=>Nat.min_le_right _ _)
  apply (listGetDWithInput xs clipped 0).of_enc_eq
  intro p
  by_cases h : p.2<p.1.length
  · simp [Nat.min_eq_left h.le]
  · have le : p.1.length≤p.2 := Nat.le_of_not_gt h
    change N (p.1.getD p.2 0)=N (p.1.getD (min p.2 p.1.length) 0)
    rw [Nat.min_eq_right le,List.getD_eq_default _ _ le,List.getD_eq_default _ _ (Nat.le_refl _)]

theorem relabel_poly : ComputableInPolyTime (fun p : List Nat×Eqn=>relabel p.1 p.2) (encPair Ns E) E := by
  let e := snd Ns E
  let v := (encAffineEquation_vars_polyTime N e)
  let ns := (fst (encPair Ns E) N).fst'
  let x := snd (encPair Ns E) N
  let out := mapWithInput (f:=fun (p : List Nat×Eqn) i=>p.1.getD i 0) v (getD_binary_poly.comp (ns.prod x))
  exact encAffineEquation_mk_polyTime N out (encAffineEquation_rhs_polyTime N e)

attribute [local irreducible] completeBoard compile relabel Saturation.normalize in
theorem new_rows_poly : ComputableInPolyTime newRows Vs G := by
  let n := (length_list N).comp names_poly
  let g := complete_board_poly.comp (n.prod compile_poly)
  let stage := names_poly.prod g
  let ns := (fst (encPair Ns G) E).fst'
  let e := snd (encPair Ns G) E
  let mapped := mapWithInput (f:=fun (p : List Nat×Equations) e=>relabel p.1 e)
    (snd Ns G) (relabel_poly.comp (ns.prod e))
  exact (Saturation.normalize_poly.comp ((fst Ns G).prod mapped)).comp stage

attribute [local irreducible] Echelon.initial Saturation.extend newRows in
theorem initial_poly : ComputableInPolyTime initial Vs G :=
  Saturation.extend_poly.comp (Echelon.initial_poly.prod new_rows_poly)

theorem reachable_size (vs : System) (n : Nat) :
    (RO ((Saturation.tick vs)^[n] (some (initial vs)))).length ≤ Saturation.storage (Ns (names vs)).length := by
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
theorem close_poly : ComputableInPolyTime close Vs RO :=
  ComputableInPolyTime.iterateWith (step:=fun vs state=>Saturation.tick vs state) (id' (encIn:=Vs))
    (unary_add' ((length_list N).comp names_poly) (const 2)) ((optionSome G).comp initial_poly)
    Saturation.tick_poly storage_poly (fun vs n _=>reachable_size vs n)

attribute [local irreducible] close Kernel.runSystem Saturation.quotient in
theorem run_poly (k : Nat) : ComputableInPolyTime (runSystem k) Vs BO := by
  apply (optionElimWithInput (body:=fun (vs : System) g=>Kernel.runSystem k (Saturation.quotient vs g))
    close_poly (const (encOut:=BO) (some false)) ((Kernel.run_poly k).comp Saturation.quotient_poly)).of_enc_eq
  intro vs
  cases h : close vs <;> simp [runSystem,h]

def scan (k : Nat) (s : TallyState) : Option Bool := runSystem k (Progression.directVectors s)

theorem scan_exact (k : Nat) (s : TallyState) (b : Bool) (hit : scan k s=some b) :
    b=true↔∃ a,Direction.Models s a := by
  have eq := run_exact k _ b hit
  rw [Progression.direct_vectors_exact] at eq
  exact eq.trans (Progression.vectors_exact s)

theorem scan_poly (k : Nat) : ComputableInPolyTime (scan k) TS BO :=
  (run_poly k).comp Progression.direct_vectors_poly

def solve (d k cap : Nat) (s : TallyState) : Option Bool :=
  (scan k s).orElse (fun _=>Echelon.solve d k cap s)

theorem solve_exact (d k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool)
    (hit : solve d k cap s=some b) : b=true↔∃ a,Direction.Models s a := by
  cases h : scan k s with
  | none => exact Echelon.solve_exact d k cap s valid b (by simpa [solve,h] using hit)
  | some c =>
    have eq : c=b := by simpa [solve,h] using hit
    subst c
    exact scan_exact k s b h

attribute [local irreducible] Echelon.solve scan in
theorem solve_poly (d k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solve d k p.1 p.2) X BO := by
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyState) b=>some b)
    ((scan_poly k).comp (snd U TS)) (Echelon.solve_poly d k) ((optionSome B).comp (snd X B))).of_enc_eq
  intro p
  cases h : scan k p.2 <;> simp [solve,h]

def solveMask (d k : Nat) (s : MaskState) : Option Bool := solve d k (TallyProject.budget s) (CombinedJoint.maskRun s)

theorem solve_mask_exact (d k : Nat) (s : MaskState) (b : Bool) (hit : solveMask d k s=some b) :
    b=true↔∃ a,Global.MaskModels s a :=
  (solve_exact d k _ _ (CombinedJoint.mask_run_valid s) b hit).trans (CombinedJoint.mask_run_exact s)

attribute [local irreducible] solve CombinedJoint.maskRun in
theorem solve_mask_poly (d k : Nat) : ComputableInPolyTime (solveMask d k) encMaskState BO :=
  (solve_poly d k).comp (TallyProject.budget_poly.prod CombinedJoint.mask_run_poly)

def solveBank (d k : Nat) (s : WidePortObstruction.ParityRow.PrivatePairs.Extract.State) : Option Bool := solveMask d k (Global.reduce s)

theorem solve_bank_exact (d k : Nat) (s : WidePortObstruction.ParityRow.PrivatePairs.Extract.State) (b : Bool) (hit : solveBank d k s=some b) :
    b=true↔∃ a,Models s a :=
  (solve_mask_exact d k (Global.reduce s) b hit).trans (Global.reduce_exact s)

attribute [local irreducible] solveMask Global.reduce in
theorem solve_bank_poly (d k : Nat) : ComputableInPolyTime (solveBank d k) (encPair XORSAT.encoding encBalances) BO :=
  (solve_mask_poly d k).comp Global.reduce_poly

theorem precision_bound : PolyBounded (fun p : Input=>(In p).length) (fun p=>precision p.1 p.2) := by
  simpa [encUnary_apply] using precision_poly.polyBounded_length

#print axioms compile_poly
#print axioms relabel_poly
#print axioms new_rows_poly
#print axioms initial_poly
#print axioms close_poly
#print axioms run_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly
#print axioms precision_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Precision



