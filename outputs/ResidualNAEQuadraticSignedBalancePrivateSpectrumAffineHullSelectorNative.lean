import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorEnergy

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyRow TallyRows TallyState encTallyRow encTallyRows encTallyState encVector)
open Global (MaskState encMaskState)
open Gram (Vector Weight)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev M := encList N
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev S := encTallyState
private abbrev G := XORSAT.encoding
private abbrev Q := encEqn
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev W := encPair N I
private abbrev C := encCoupling
private abbrev Cs := encList C
private abbrev E := encEnergy
private abbrev O := encOption B
private abbrev A := encPair N T
private abbrev H := encPair T (encPair Is V)
private abbrev X := encPair U S

theorem source_poly : ComputableInPolyTime source N N := binary_pair' (const 0) id'

theorem selector_poly : ComputableInPolyTime (fun p : Nat×Nat=>selector p.1 p.2) (encPair N N) N :=
  binary_pair' (const 1) (binary_pair' (fst N N) (snd N N))

attribute [local irreducible] AffineObservation.unitVector TallyAffine.residue TallyProject.box in
theorem parity_row_poly : ComputableInPolyTime parityRow Q T := by
  let vars := encAffineEquation_vars_polyTime N (id' (encIn:=Q))
  let v := AffineObservation.unit_vector_poly.comp vars
  let box := TallyProject.box_poly.comp ((length_list N).comp vars)
  let stage := v.prod ((encAffineEquation_rhs_polyTime N (id' (encIn:=Q))).prod box)
  let src := fst (encPair V (encPair B Is)) I
  let cond := TallyAffine.residue_poly.comp (src.fst'.prod (src.snd'.fst'.prod (snd (encPair V (encPair B Is)) I)))
  let domain := filterWithInput (test:=fun (p : Vector×Bool×List Int) z=>TallyAffine.residue p.1 p.2.1 z)
    (snd V (encPair B Is)).snd' cond
  exact ((fst V (encPair B Is)).prod domain).comp stage

theorem base_rows_poly : ComputableInPolyTime baseRows S Ts :=
  listAppend' (snd G Ts) ((map parity_row_poly).comp (fst G Ts))

theorem entries_poly : ComputableInPolyTime (fun p : Nat×List Int=>entries p.1 0 p.2) (encPair N Is) V := by
  let data := (zipIdx I).comp (snd N Is)
  let key := encPair I U
  let ctx := fst (encPair N Is) key
  let row := snd (encPair N Is) key
  exact mapWithInput (f:=fun (p : Nat×List Int) (v : Int×Nat)=>(selector p.1 v.2,v.1))
    data ((selector_poly.comp (ctx.fst'.prod (unary_to_binary.comp row.snd'))).prod row.fst')

theorem source_weights_poly : ComputableInPolyTime sourceWeights T V :=
  (map ((source_poly.comp (fst N I)).prod (intBin_mul' (const 2) (snd N I)))).comp (fst V Is)

theorem negative_weights_poly : ComputableInPolyTime negativeWeights V V :=
  map ((fst N I).prod (intBin_neg.comp (snd N I)))

theorem fixed_vector_poly : ComputableInPolyTime (fun p : Vector×Int=>fixedVector p.1 p.2) (encPair V I) V :=
  listAppend' (fst V I) (cons' ((const (encOut:=N) anchor).prod (intBin_neg.comp (snd V I))) (const (encOut:=V) []))

attribute [local irreducible] entries sourceWeights negativeWeights fixedVector in
theorem row_vectors_poly : ComputableInPolyTime (fun p : Nat×TallyRow=>rowVectors p.1 p.2) A Vs := by
  let initial := (id' (encIn:=A)).prod ((AutarkyProfile.dedup_poly I).comp (snd N T).snd')
  let ctx := fst A Is
  let ds := snd A Is
  let once := ctx.snd'.prod (ds.prod (entries_poly.comp (ctx.fst'.prod ds)))
  let stage := once.comp initial
  let r := fst T (encPair Is V)
  let d := (snd T (encPair Is V)).fst'
  let entries := (snd T (encPair Is V)).snd'
  let count := (map ((fst N I).prod (const (encOut:=I) 1))).comp entries
  let target := intBin_sub' (const 2) (intBin_natCast.comp ((length_list_binary I).comp d))
  let first := fixed_vector_poly.comp (count.prod target)
  let mixed := listAppend' (source_weights_poly.comp r) (negative_weights_poly.comp entries)
  let second := fixed_vector_poly.comp (mixed.prod (intBin_sum.comp d))
  exact (cons' first (cons' second (const (encOut:=Vs) []))).comp stage

attribute [local irreducible] rowVectors baseRows in
theorem vectors_poly : ComputableInPolyTime vectors S Vs := by
  let indexed := (zipIdx T).comp base_rows_poly
  let item := snd S (encPair T U)
  let read := row_vectors_poly.comp ((unary_to_binary.comp item.snd').prod item.fst')
  exact flatMapWithInput (encB:=V) (f:=fun (_ : TallyState) (p : TallyRow×Nat)=>rowVectors p.2 p.1) indexed read

theorem edges_poly : ComputableInPolyTime edges Vs Cs :=
  flatMapWithInput (encB:=C) (f:=fun (_ : List Vector) v=>Gram.interactions v) id'
    (Gram.interactions_poly.comp (snd Vs V))

theorem diagonal_poly : ComputableInPolyTime diagonal Vs I := intBin_sum.comp (map Gram.diagonal_poly)

attribute [local irreducible] vectors in
theorem raw_poly : ComputableInPolyTime raw S E :=
  (((intBin_neg.comp diagonal_poly).prod edges_poly).comp vectors_poly)

theorem compiled_poly : ComputableInPolyTime compiled S E := CliqueBalance.Recover.normalize_poly.comp raw_poly

theorem decide_exact_poly (k : Nat) : ComputableInPolyTime (decideExact k) S O :=
  (AffineHull.Centered.Restriction.oracle_poly k).comp compiled_poly

attribute [local irreducible] AffineHull.Centered.Restriction.solve decideExact in
theorem solve_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solve k p.1 p.2) X O := by
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyState) b=>some b) (AffineHull.Centered.Restriction.solve_poly k)
    ((decide_exact_poly k).comp (snd U S)) ((optionSome B).comp (snd X B))).of_enc_eq
  intro p
  cases h : AffineHull.Centered.Restriction.solve k p.1 p.2 <;> simp [solve,h]

def solveMask (k : Nat) (s : MaskState) : Option Bool := solve k (TallyProject.budget s) (CombinedJoint.maskRun s)

theorem solve_mask_exact (k : Nat) (s : MaskState) (b : Bool) (hit : solveMask k s=some b) :
    b=true↔∃ a,Global.MaskModels s a :=
  (solve_exact k _ _ (CombinedJoint.mask_run_valid s) b hit).trans (CombinedJoint.mask_run_exact s)

attribute [local irreducible] solve CombinedJoint.maskRun in
theorem solve_mask_poly (k : Nat) : ComputableInPolyTime (solveMask k) encMaskState O :=
  (solve_poly k).comp (TallyProject.budget_poly.prod CombinedJoint.mask_run_poly)

def solveBank (k : Nat) (s : State) : Option Bool := solveMask k (Global.reduce s)

theorem solve_bank_exact (k : Nat) (s : State) (b : Bool) (hit : solveBank k s=some b) : b=true↔∃ a,Models s a :=
  (solve_mask_exact k (Global.reduce s) b hit).trans (Global.reduce_exact s)

attribute [local irreducible] solveMask Global.reduce in
theorem solve_bank_poly (k : Nat) : ComputableInPolyTime (solveBank k) (encPair XORSAT.encoding encBalances) O :=
  (solve_mask_poly k).comp Global.reduce_poly

theorem row_count (i : Nat) (r : TallyRow) : (rowVectors i r).length=2 := rfl

theorem row_entries (i : Nat) (r : TallyRow) :
    ((rowVectors i r).map List.length).sum=r.1.length+2*r.2.dedup.length+2 := by
  simp [rowVectors,fixedVector,countWeights,entries,sourceWeights,negativeWeights]
  omega

theorem vector_count (s : TallyState) : (vectors s).length=2*(baseRows s).length := by
  simp [vectors,List.length_flatMap,row_count,List.map_const',List.sum_replicate,Nat.mul_comm]

theorem parity_domain_bound (e : Eqn) : (parityRow e).2.length≤2*e.vars.length+1 := by
  unfold parityRow
  exact (List.length_filter_le _ _).trans (by simp [TallyProject.box])

#print axioms parity_row_poly
#print axioms entries_poly
#print axioms row_vectors_poly
#print axioms vectors_poly
#print axioms compiled_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly
#print axioms row_entries
#print axioms vector_count
#print axioms parity_domain_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector
