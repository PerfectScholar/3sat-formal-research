import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorProgressionNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorProgressionParity

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Progression

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyRow TallyState encTallyRow encTallyRows encTallyState encVector)
open Gram (Vector)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn encEqn)
open WidePortObstruction.ParityRow (target)
open Global (MaskState encMaskState)
open TallyBank (ValidState)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
open Iteration (Feasible)
attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 2500000

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev O := encOption B
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev S := encTallyState
private abbrev A := encPair N T
private abbrev C := encPair I Is
private abbrev E := encEnergy
private abbrev Q := encEqn
private abbrev G := XORSAT.encoding
private abbrev J := encPair N Q
private abbrev X := encPair U S

attribute [local irreducible] recognize Factor.compactRow Factor.factoredVector in
theorem row_poly : ComputableInPolyTime (fun p : Nat×TallyRow=>row p.1 p.2) A Vs := by
  apply (optionElimWithInput (body:=fun (p : Nat×TallyRow) c=>[Factor.factoredVector p.1 p.2 c])
    (recognize_poly.comp (snd N T).snd') Factor.compact_row_poly
    (cons' Factor.factored_vector_poly (const (encOut:=Vs) []))).of_enc_eq
  intro p
  cases h : recognize p.2.2 <;> simp [row,h]

private theorem variable_count_poly : ComputableInPolyTime (fun e : Eqn=>e.vars.length) Q N :=
  (length_list_binary N).comp (encAffineEquation_vars_polyTime N (id' (encIn:=Q)))

private theorem rhs_target_poly : ComputableInPolyTime (fun e : Eqn=>target e.rhs) Q N :=
  (encAffineEquation_rhs_polyTime N (id' (encIn:=Q))).ite (const 1) (const 0)

theorem parity_code_poly : ComputableInPolyTime parityCode Q C := by
  let t := rhs_target_poly
  let n := variable_count_poly
  let b := intBin_sub' (intBin_mul' (const 2) (intBin_natCast.comp t)) (intBin_natCast.comp n)
  let m := binary_div' (binary_sub' n t) (const 2)
  exact b.prod (pieces_poly.comp ((const (encOut:=I) 4).prod m))

theorem parity_possible_poly : ComputableInPolyTime parityPossible Q B :=
  binary_le' rhs_target_poly variable_count_poly

attribute [local irreducible] parityCode parityPossible Factor.factoredVector rowVectors AffineObservation.unitVector in
theorem direct_parity_poly : ComputableInPolyTime (fun p : Nat×Eqn=>directParity p.1 p.2) J Vs := by
  let e := snd N Q
  let vars := (encAffineEquation_vars_polyTime N (id' (encIn:=Q))).comp e
  let unit := (AffineObservation.unit_vector_poly.comp vars).prod (const (encOut:=Is) [])
  let r := (fst N Q).prod unit
  let vector := Factor.factored_vector_poly.comp (r.prod (parity_code_poly.comp e))
  let first := cons' vector (const (encOut:=Vs) [])
  let fallback := row_vectors_poly.comp r
  exact (parity_possible_poly.comp e).ite first fallback

attribute [local irreducible] row directParity in
theorem direct_vectors_poly : ComputableInPolyTime directVectors S Vs := by
  let rows := (zipIdx T).comp (snd G Ts)
  let item := snd S (encPair T U)
  let process := row_poly.comp ((unary_to_binary.comp item.snd').prod item.fst')
  let original := flatMapWithInput (encB:=V)
    (f:=fun (_ : TallyState) (p : TallyRow×Nat)=>row p.2 p.1) rows process
  let eqns := (zipIdx Q).comp (fst G Ts)
  let cell := snd S (encPair Q U)
  let offset := (length_list_binary T).comp (fst S (encPair Q U)).snd'
  let index := binary_add' offset (unary_to_binary.comp cell.snd')
  let translated := direct_parity_poly.comp (index.prod cell.fst')
  let affine := flatMapWithInput (encB:=V)
    (f:=fun (s : TallyState) (p : Eqn×Nat)=>directParity (s.2.length+p.2) p.1) eqns translated
  exact listAppend' original affine

def directRaw (s : TallyState) : Energy := (-diagonal (directVectors s),edges (directVectors s))

def directEnergy (s : TallyState) : Energy := Budget.normalize (directRaw s)

theorem direct_energy_exact (s : TallyState) : Feasible (directEnergy s)↔∃ a,Direction.Models s a := by
  have eq : directEnergy s=compiled s := by simp [directEnergy,directRaw,compiled,raw,direct_vectors_exact]
  rw [eq]
  exact compiled_exact s

attribute [local irreducible] directVectors in
theorem direct_raw_poly : ComputableInPolyTime directRaw S E :=
  (((intBin_neg.comp diagonal_poly).prod edges_poly).comp direct_vectors_poly)

theorem direct_energy_poly : ComputableInPolyTime directEnergy S E :=
  CliqueBalance.Recover.normalize_poly.comp direct_raw_poly

def decideDirect (k : Nat) (s : TallyState) : Option Bool :=
  AffineHull.Centered.Restriction.oracle k (directEnergy s)

theorem decide_direct_exact (k : Nat) (s : TallyState) (b : Bool) (hit : decideDirect k s=some b) :
    b=true↔∃ a,Direction.Models s a :=
  (AffineHull.Centered.Restriction.oracle_exact k _ b hit).trans (direct_energy_exact s)

theorem decide_direct_poly (k : Nat) : ComputableInPolyTime (decideDirect k) S O :=
  (AffineHull.Centered.Restriction.oracle_poly k).comp direct_energy_poly

def solve (k cap : Nat) (s : TallyState) : Option Bool :=
  (decideDirect k s).orElse (fun _=>Factor.solve k cap s)

theorem solve_exact (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool)
    (hit : solve k cap s=some b) : b=true↔∃ a,Direction.Models s a := by
  cases h : decideDirect k s with
  | none => exact Factor.solve_exact k cap s valid b (by simpa [solve,h] using hit)
  | some c =>
    have eq : c=b := by simpa [solve,h] using hit
    subst c
    exact decide_direct_exact k s b h

attribute [local irreducible] Factor.solve decideDirect in
theorem solve_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solve k p.1 p.2) X O := by
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyState) b=>some b)
    ((decide_direct_poly k).comp (snd U S)) (Factor.solve_poly k) ((optionSome B).comp (snd X B))).of_enc_eq
  intro p
  cases h : decideDirect k p.2 <;> simp [solve,h]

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

#print axioms row_poly
#print axioms parity_code_poly
#print axioms direct_parity_poly
#print axioms direct_vectors_poly
#print axioms direct_energy_exact
#print axioms direct_energy_poly
#print axioms decide_direct_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Progression

