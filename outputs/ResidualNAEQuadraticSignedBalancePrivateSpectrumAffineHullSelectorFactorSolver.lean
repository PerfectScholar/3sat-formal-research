import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorFactorEnergy
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorFactorNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Factor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyRow TallyState encTallyRow encTallyRows encTallyState encVector)
open Gram (Vector)
open Global (MaskState encMaskState)
open TallyBank (ValidState)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 2600000

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev O := encOption B
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev T := encTallyRow
private abbrev S := encTallyState
private abbrev A := encPair N T
private abbrev C := encPair I Is
private abbrev E := encEnergy
private abbrev X := encPair U S

attribute [local irreducible] sourceWeights negativeWeights entries fixedVector in
theorem factored_vector_poly : ComputableInPolyTime
    (fun p : (Nat×TallyRow)×Code=>factoredVector p.1.1 p.1.2 p.2) (encPair A C) V := by
  let rc := fst A C
  let code := snd A C
  let privatePart := entries_poly.comp (rc.fst'.prod code.snd')
  let mixed := listAppend' (source_weights_poly.comp rc.snd') (negative_weights_poly.comp privatePart)
  let target := intBin_add' (intBin_mul' (const 2) code.fst') (intBin_sum.comp code.snd')
  exact fixed_vector_poly.comp (mixed.prod target)

attribute [local irreducible] recognize rowVectors factoredVector in
theorem compact_row_poly : ComputableInPolyTime (fun p : Nat×TallyRow=>compactRow p.1 p.2) A Vs := by
  apply (optionElimWithInput (body:=fun (p : Nat×TallyRow) c=>[factoredVector p.1 p.2 c])
    (recognize_poly.comp (snd N T).snd') row_vectors_poly
    (cons' factored_vector_poly (const (encOut:=Vs) []))).of_enc_eq
  intro p
  cases h : recognize p.2.2 <;> simp [compactRow,h]

attribute [local irreducible] baseRows compactRow in
theorem compact_vectors_poly : ComputableInPolyTime compactVectors S Vs := by
  let indexed := (zipIdx T).comp base_rows_poly
  let item := snd S (encPair T U)
  let process := compact_row_poly.comp ((unary_to_binary.comp item.snd').prod item.fst')
  exact flatMapWithInput (encB:=V)
    (f:=fun (_ : TallyState) (p : TallyRow×Nat)=>compactRow p.2 p.1) indexed process

attribute [local irreducible] compactVectors in
theorem compact_raw_poly : ComputableInPolyTime compactRaw S E :=
  (((intBin_neg.comp diagonal_poly).prod edges_poly).comp compact_vectors_poly)

theorem compact_energy_poly : ComputableInPolyTime compactEnergy S E :=
  CliqueBalance.Recover.normalize_poly.comp compact_raw_poly

theorem decide_compact_poly (k : Nat) : ComputableInPolyTime (decideCompact k) S O :=
  (AffineHull.Centered.Restriction.oracle_poly k).comp compact_energy_poly

def solve (k cap : Nat) (s : TallyState) : Option Bool :=
  (decideCompact k s).orElse (fun _=>Selector.solve k cap s)

theorem solve_exact (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool)
    (hit : solve k cap s=some b) : b=true↔∃ a,Direction.Models s a := by
  cases h : decideCompact k s with
  | none => exact Selector.solve_exact k cap s valid b (by simpa [solve,h] using hit)
  | some c =>
    have eq : c=b := by simpa [solve,h] using hit
    subst c
    exact decide_compact_exact k s b h

attribute [local irreducible] Selector.solve decideCompact in
theorem solve_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solve k p.1 p.2) X O := by
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyState) b=>some b)
    ((decide_compact_poly k).comp (snd U S)) (Selector.solve_poly k) ((optionSome B).comp (snd X B))).of_enc_eq
  intro p
  cases h : decideCompact k p.2 <;> simp [solve,h]

def solveMask (k : Nat) (s : MaskState) : Option Bool := solve k (TallyProject.budget s) (CombinedJoint.maskRun s)

theorem solve_mask_exact (k : Nat) (s : MaskState) (b : Bool) (hit : solveMask k s=some b) :
    b=true↔∃ a,Global.MaskModels s a :=
  (solve_exact k _ _ (CombinedJoint.mask_run_valid s) b hit).trans (CombinedJoint.mask_run_exact s)

attribute [local irreducible] solve CombinedJoint.maskRun in
theorem solve_mask_poly (k : Nat) : ComputableInPolyTime (solveMask k) encMaskState O :=
  (solve_poly k).comp (TallyProject.budget_poly.prod CombinedJoint.mask_run_poly)

def solveBank (k : Nat) (s : State) : Option Bool := solveMask k (Global.reduce s)

theorem solve_bank_exact (k : Nat) (s : State) (b : Bool) (hit : solveBank k s=some b) :
    b=true↔∃ a,Models s a :=
  (solve_mask_exact k (Global.reduce s) b hit).trans (Global.reduce_exact s)

attribute [local irreducible] solveMask Global.reduce in
theorem solve_bank_poly (k : Nat) : ComputableInPolyTime (solveBank k) (encPair XORSAT.encoding encBalances) O :=
  (solve_mask_poly k).comp Global.reduce_poly

#print axioms factored_vector_poly
#print axioms compact_row_poly
#print axioms compact_vectors_poly
#print axioms compact_energy_poly
#print axioms decide_compact_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Factor

