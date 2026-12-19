import ResidualNAEGlobalCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length

/-! Native costs for the pair table, recognition, and the signed scope certificate. -/
namespace CanonicalResidual.NAE.GlobalCut

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth

private abbrev E := encList encNat
private abbrev H := encList E
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev K := encPair encNat encNat
private abbrev T := encList K
private abbrev S := encPair L L
private abbrev W := encList S

private theorem pairs_poly {A : Type} (e : A ↪ List Bool) :
    ComputableInPolyTime (@pairs A) (encList e) (encList (encPair e e)) := by
  let ctx := encPair (encList e) e
  have per : ComputableInPolyTime (fun p : List A × A => p.1.map (p.2, ·))
      ctx (encList (encPair e e)) :=
    mapWithInput (fst (encList e) e)
      (((fst ctx e).snd').prod (snd ctx e))
  exact flatMapWithInput id' per

theorem pairTable_poly : ComputableInPolyTime pairTable H T :=
  NAE.listFlatMap_poly (pairs_poly encNat)

private theorem litPairs_poly : ComputableInPolyTime litPairs C W :=
  NAE.listFlatMap_poly (pairs_poly L)

private theorem sameSign_poly : ComputableInPolyTime sameSign S encBool :=
  beq (fst L L).snd' (snd L L).snd'

private theorem namesOf_poly : ComputableInPolyTime namesOf S K :=
  (fst L L).fst'.prod (snd L L).fst'

private theorem positive_poly : ComputableInPolyTime positive W T :=
  (map namesOf_poly).comp (filter sameSign_poly)

private theorem negative_poly : ComputableInPolyTime negative W T :=
  (map namesOf_poly).comp (filter (bool_not.comp sameSign_poly))

private theorem different_poly : ComputableInPolyTime different K encBool :=
  bool_not.comp (beq (fst encNat encNat) (snd encNat encNat))

private theorem count_poly : ComputableInPolyTime (fun p : List Pair × Pair => p.1.count p.2)
    (encPair T K) encNat := by
  let E := encPair T K
  have filtered := filterWithInput (test := fun (p : List Pair × Pair) k => k == p.2)
    (fst T K) (beq (snd E K) (fst E K).snd')
  exact ((length_list_binary K).comp filtered).of_enc_eq (fun p => by
    simp only [List.count_eq_length_filter,Function.comp_apply])

private abbrev Tables := Nat × (List Pair × (List Pair × List Pair))
private abbrev encTables := encPair encNat (encPair T (encPair T T))

theorem dominates_poly :
    ComputableInPolyTime (fun t : Tables => dominates t.1 t.2.1 t.2.2.1 t.2.2.2)
      encTables encBool := by
  let t := snd encNat (encPair T (encPair T T))
  have candidates := listAppend' t.fst' t.snd'.fst'
  have keys := (AutarkyProfile.dedup_poly K).comp ((filter different_poly).comp candidates)
  let state := fst encTables K
  let k := snd encTables K
  let data := state.snd'
  let pos := count_poly.comp (data.snd'.snd'.prod k)
  let neg := count_poly.comp (data.snd'.fst'.prod k)
  let src := count_poly.comp (data.fst'.prod k)
  let demand := binary_add' (binary_mul' state.fst' src) neg
  have enough : ComputableInPolyTime
      (fun p : Tables × Pair => decide (p.1.1*p.1.2.1.count p.2 + p.1.2.2.1.count p.2 ≤
        p.1.2.2.2.count p.2)) (encPair encTables K) encBool :=
    (bool_not.comp (binary_lt' pos demand)).of_enc_eq (fun p => by
      apply congrArg encBool
      apply Bool.eq_iff_iff.mpr
      simp)
  exact allWithInput keys enough

abbrev CheckInput := EdgeRows × (Nat × CNF Nat)
abbrev encCheck := encPair H (encPair encNat C)

theorem check_poly : ComputableInPolyTime (fun x : CheckInput => check x.1 x.2.1 x.2.2)
    encCheck encBool := by
  let r := fst H (encPair encNat C)
  let q := snd H (encPair encNat C)
  let d := q.fst'
  let table := pairTable_poly.comp r
  let ps := litPairs_poly.comp q.snd'
  let neg := negative_poly.comp ps
  let pos := positive_poly.comp ps
  have counts := dominates_poly.comp (d.prod (table.prod (neg.prod pos)))
  let size := (length_list_binary E).comp r
  let wanted := binary_mul' (const 4) size
  let negCount := (length_list_binary K).comp neg
  let threshold := binary_mul' (const 2) (binary_add' (binary_mul' d wanted) negCount)
  let cost := (length_list_binary S).comp ps
  exact bool_and' counts (binary_lt' cost threshold)

private theorem opposite_poly : ComputableInPolyTime opposite R R := by
  have flip : ComputableInPolyTime Unate.flip L L :=
    (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  exact map flip

private theorem covers_poly : ComputableInPolyTime
    (fun p : CNF Nat × Clause Nat => AffineCertificate.covers p.1 p.2)
    (encPair C R) encBool := by
  let state := encPair C R
  let candidate := encPair state R
  let source := (fst candidate L).fst'.snd'
  let literal := snd candidate L
  have test : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Clause Nat =>
      p.2.all fun l => p.1.2.contains l) candidate encBool :=
    allWithInput (snd state R) (PureSweep.contains_poly.comp (source.prod literal))
  exact anyWithInput (fst C R) test

private theorem usable_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => usable p.1 p.2)
    (encPair C R) encBool := by
  let row := snd C R
  have three := decide_eq' ((length_list L).comp row) (const 3)
  have positive := allWithInput (test := fun (_ : CNF Nat × Clause Nat) l => l.2)
    row (snd (encPair C R) L).snd'
  have covered := covers_poly.comp ((fst C R).prod (opposite_poly.comp row))
  exact bool_and' (bool_and' three positive) covered

theorem recover_poly : ComputableInPolyTime recover C H :=
  (map (map (fst encNat encBool))).comp (filterWithInput id' usable_poly)

theorem checkCNF_poly :
    ComputableInPolyTime (fun x : CNF Nat × (Nat × CNF Nat) => checkCNF x.1 x.2.1 x.2.2)
      (encPair C (encPair encNat C)) encBool :=
  check_poly.comp ((recover_poly.comp (fst C (encPair encNat C))).prod (snd C (encPair encNat C)))

theorem vertexNames_poly : ComputableInPolyTime vertexNames H E := by
  have flatten : ComputableInPolyTime (List.flatten : EdgeRows → List Nat) H E :=
    (NAE.listFlatMap_poly (id' (encIn := E))).of_enc_eq (fun rows => by simp [List.flatMap_def])
  exact (AutarkyProfile.dedup_poly encNat).comp flatten

private theorem signedNames_poly : ComputableInPolyTime (fun names : List Nat => names.map (·,true)) E R :=
  map ((id' (encIn := encNat)).prod (const true))

private theorem oneScope_poly : ComputableInPolyTime oneScope H C :=
  cons' (signedNames_poly.comp vertexNames_poly) (const [])

private theorem topology_poly : ComputableInPolyTime topology H ParityReach.encEdges := by
  have toEdge : ComputableInPolyTime (fun p : Pair => (p.1,p.2,false)) K ParityReach.encEdge :=
    (fst encNat encNat).prod ((snd encNat encNat).prod (const false))
  have keys := (AutarkyProfile.dedup_poly K).comp ((filter different_poly).comp pairTable_poly)
  exact (map toEdge).comp keys

set_option maxHeartbeats 600000 in
private theorem componentScopes_poly : ComputableInPolyTime componentScopes H C := by
  let base := encPair E ParityReach.encEdges
  let entry := encPair base encNat
  let view := encPair E ParityReach.encMarks
  let cell := encPair view encNat
  let state := fst base encNat
  let v := snd base encNat
  have init : ComputableInPolyTime (fun p : (List Nat × List ParityReach.Edge) × Nat => [(p.2,false)])
      entry ParityReach.encMarks :=
    cons' (v.prod (const (encOut := encBool) false)) (const [])
  have marks : ComputableInPolyTime
      (fun p : (List Nat × List ParityReach.Edge) × Nat => ParityReach.anchored (p.1.2,[(p.2,false)]))
      entry ParityReach.encMarks := ParityReach.anchored_poly.comp (state.snd'.prod init)
  have included : ComputableInPolyTime
      (fun p : (List Nat × List ParityReach.Mark) × Nat => p.1.2.contains (p.2,false)) cell encBool :=
    PureSweep.contains_poly.comp ((fst view encNat).snd'.prod ((snd view encNat).prod (const false)))
  have retained : ComputableInPolyTime
      (fun p : List Nat × List ParityReach.Mark => p.1.filter (fun w => p.2.contains (w,false))) view E :=
    filterWithInput (fst E ParityReach.encMarks) included
  have row : ComputableInPolyTime
      (fun p : (List Nat × List ParityReach.Edge) × Nat => componentScope p.1.1 p.1.2 p.2) entry R := by
    refine (signedNames_poly.comp (retained.comp (state.fst'.prod marks))).of_enc_eq ?_
    intro p
    rfl
  have many : ComputableInPolyTime
      (fun p : List Nat × List ParityReach.Edge => p.1.map (componentScope p.1 p.2)) base C :=
    mapWithInput (fst E ParityReach.encEdges) row
  refine (AutarkyProfile.uniqueRows_poly.comp (many.comp (vertexNames_poly.prod topology_poly))).of_enc_eq ?_
  intro r
  rfl

theorem reject_poly : ComputableInPolyTime reject C encBool :=
  check_poly.comp ((id'.prod ((const 1).prod oneScope_poly)).comp recover_poly)

theorem rejectFactored_poly : ComputableInPolyTime rejectFactored C encBool :=
  check_poly.comp ((id'.prod ((const 1).prod componentScopes_poly)).comp recover_poly)

theorem rejectWithSaturation_poly : ComputableInPolyTime rejectWithSaturation C encBool := by
  exact (reject_poly.ite (const true)
    (rejectFactored_poly.ite (const true) ProjectionWidth.AffinePairSaturation.reject_poly)).of_enc_eq
    (fun f => by cases h : reject f <;> cases g : rejectFactored f <;> simp [rejectWithSaturation,h,g])

theorem computableInPolyTime_opposite : ComputableInPolyTime opposite R R := opposite_poly

theorem computableInPolyTime_covers :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => AffineCertificate.covers p.1 p.2)
      (encPair C R) encBool := covers_poly

theorem computableInPolyTime_litPairs : ComputableInPolyTime litPairs C W := litPairs_poly

end CanonicalResidual.NAE.GlobalCut
