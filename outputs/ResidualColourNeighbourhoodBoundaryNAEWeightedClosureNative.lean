import ResidualColourNeighbourhoodBoundaryNAEWeightedClosure

namespace CanonicalResidual.NAE.LowOccurrence.Weighted

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev U := encUnary
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev W := encPair R I
private abbrev Ws := encList W
private abbrev V := encList N
private abbrev X := encPair Ws N

theorem zeroize_poly : ComputableInPolyTime zeroize W W := by
  let row := fst R I
  let weight := snd R I
  let len := (length_list_binary L).comp row
  refine ((binary_lt' len (const 2)).ite ((const []).prod weight) (id' (encIn:=W))).of_enc_eq ?_
  intro r
  simp [zeroize,Function.comp_apply]

theorem canonical_row_poly : ComputableInPolyTime canonicalRow W Ws :=
  (map zeroize_poly).comp clean_weighted_poly

theorem canonical_poly : ComputableInPolyTime canonical Ws Ws :=
  (flatten W).comp (map canonical_row_poly)

theorem names_poly : ComputableInPolyTime names Ws V :=
  vars_poly.comp (map (fst R I))

private theorem carries_poly : ComputableInPolyTime (fun p : Nat×WeightedRow=>carries p.1 p.2.1)
    (encPair N W) B :=
  contains ((map (fst N B)).comp (snd N W).fst') (fst N W)

theorem hits_poly : ComputableInPolyTime (fun p : WeightedFormula×Nat=>hits p.1 p.2) X Ws := by
  let frame := fst X W
  let r := snd X W
  exact filterWithInput (test:=fun (p : WeightedFormula×Nat) (r : WeightedRow)=>carries p.2 r.1)
    (fst Ws N) (carries_poly.comp (frame.snd'.prod r))

theorem rest_poly : ComputableInPolyTime (fun p : WeightedFormula×Nat=>rest p.1 p.2) X Ws := by
  let frame := fst X W
  let r := snd X W
  exact filterWithInput (test:=fun (p : WeightedFormula×Nat) (r : WeightedRow)=> !carries p.2 r.1)
    (fst Ws N) (bool_not.comp (carries_poly.comp (frame.snd'.prod r)))

theorem degree_poly : ComputableInPolyTime (fun p : WeightedFormula×Nat=>degree p.1 p.2) X N :=
  (length_list_binary W).comp hits_poly

private theorem eligible_poly : ComputableInPolyTime (fun p : WeightedFormula×Nat=>Eligible p.1 p.2) X B := by
  let d := degree_poly
  exact (bool_and' (binary_lt' (const 0) d) (binary_le' d (const 2))).of_enc_eq (fun p=>by
    simp [Eligible])

theorem pivot_poly : ComputableInPolyTime pivot Ws N := by
  let selected := filterWithInput (test:=Eligible) names_poly eligible_poly
  exact (headD (encA:=N) 0).comp selected

theorem reduce_at_poly : ComputableInPolyTime (fun p : WeightedFormula×Nat=>reduceAt p.1 p.2) X Ws := by
  let incident := hits_poly
  let x := snd Ws N
  let count := (length_list_binary W).comp incident
  let r := listGetDWithInput incident (const (encOut:=U) 0) (([],0):WeightedRow)
  let s := listGetDWithInput incident (const (encOut:=U) 1) (([],0):WeightedRow)
  let fusion := canonical_row_poly.comp (fuse_weighted_poly.comp (x.prod (r.prod s)))
  let out := listAppend' fusion rest_poly
  refine ((beq count (const 1)).ite rest_poly ((beq count (const 2)).ite out (fst Ws N))).of_enc_eq ?_
  rintro ⟨f,v⟩
  unfold reduceAt
  cases h : hits f v with
  | nil => simp [h,Function.comp_apply]
  | cons r rs =>
    rcases rs with _ | ⟨s,_ | ⟨t,ts⟩⟩ <;> simp [h,Function.comp_apply,List.getD]

theorem step_poly : ComputableInPolyTime step Ws Ws :=
  reduce_at_poly.comp ((id' (encIn:=Ws)).prod pivot_poly)

private theorem row_flip_size (r : Row) : (R (r.map opposite)).length≤(R r).length := by
  apply length_encList_map_le L L
  intro l _
  simp [opposite,encBool_apply]

private theorem row_fused_size (v : Nat) (r s : Row) :
    (R (fused v r s)).length≤(R r).length+(R s).length := by
  have first : (R (tailAt v r)).length≤(R r).length := length_encList_sublist L List.filter_sublist
  have next : (R (tailAt v s)).length≤(R s).length := length_encList_sublist L List.filter_sublist
  have both : (R ((tailAt v s).map opposite)).length≤(R s).length :=
    (row_flip_size _).trans next
  unfold fused
  change (encList L (_++_)).length≤_
  rw [encList_append,List.length_append]
  change (R (tailAt v r)).length+(R (if _ then _ else _)).length≤_
  split <;> omega

private theorem fuse_size (v : Nat) (r s : WeightedRow) :
    (W (fuseWeighted v r s)).length≤(W r).length+(W s).length := by
  have row := row_fused_size v r.1 s.1
  have weight : (I (min r.2 s.2)).length≤(I r.2).length+(I s.2).length := by
    by_cases le : r.2 ≤ s.2
    · rw [min_eq_left le]; omega
    · rw [min_eq_right (le_of_not_ge le)]; omega
  simp only [length_encPair,fuseWeighted]
  omega

private theorem zeroize_size (r : WeightedRow) : (W (zeroize r)).length≤(W r).length := by
  unfold zeroize
  split
  · simp only [length_encPair]
    have e : (R []).length=0 := rfl
    omega
  · exact le_rfl

private theorem canonical_row_size (r : WeightedRow) :
    (Ws (canonicalRow r)).length≤(Ws [r]).length := by
  unfold canonicalRow cleanWeighted clean
  split
  · simp [encList_nil]
  · change (Ws [zeroize (r.1.dedup,r.2)]).length≤(Ws [r]).length
    have small := zeroize_size (r.1.dedup,r.2)
    have dedup : (R r.1.dedup).length≤(R r.1).length := length_encList_sublist L (List.dedup_sublist _)
    have sub : (W (r.1.dedup,r.2)).length≤(W r).length := by
      simp only [length_encPair]
      omega
    simp only [encList_cons,encList_nil,List.length_append,List.length_nil,length_frame]
    omega

private theorem ws_append (f g : WeightedFormula) :
    (Ws (f++g)).length=(Ws f).length+(Ws g).length := by
  change (encList W (f++g)).length=_
  rw [encList_append,List.length_append]

private theorem ws_perm {f g : WeightedFormula} (h : f.Perm g) :
    (Ws f).length=(Ws g).length := by
  rw [length_encList,length_encList]
  exact (h.map _).sum_eq

theorem canonical_size (f : WeightedFormula) : (Ws (canonical f)).length≤(Ws f).length := by
  induction f with
  | nil => exact le_rfl
  | cons r rs ih =>
    change (Ws (canonicalRow r++canonical rs)).length≤(Ws ([r]++rs)).length
    rw [ws_append,ws_append]
    have h := canonical_row_size r
    omega

private theorem fused_canonical_size (v : Nat) (r s : WeightedRow) :
    (Ws (canonicalRow (fuseWeighted v r s))).length≤(Ws [r,s]).length := by
  have h := canonical_row_size (fuseWeighted v r s)
  have fuse := fuse_size v r s
  simp only [encList_cons,encList_nil,List.length_append,List.length_nil,length_frame] at h ⊢
  omega

theorem reduce_size (f : WeightedFormula) (v : Nat) :
    (Ws (reduceAt f v)).length≤(Ws f).length := by
  have p := ws_perm (partition_perm f v)
  rw [ws_append] at p
  unfold reduceAt
  cases h : hits f v with
  | nil => exact le_rfl
  | cons r rs =>
    cases rs with
    | nil =>
      change (Ws (rest f v)).length≤(Ws f).length
      omega
    | cons s ss =>
      cases ss with
      | nil =>
        rw [ws_append]
        rw [h] at p
        have bound := fused_canonical_size v r s
        omega
      | cons q qs => exact le_rfl

theorem iterate_size (f : WeightedFormula) (n : Nat) :
    (Ws (step^[n] f)).length≤(Ws f).length := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (reduce_size _ _).trans ih

theorem run_poly : ComputableInPolyTime run Ws Ws := by
  have replay := iterateWith (step:=fun (_ : WeightedFormula) f=>step f)
    (id' (encIn:=Ws)) (length_list W) canonical_poly (step_poly.comp (snd Ws Ws))
    canonical_poly.polyBounded_length (fun f i _=>iterate_size (canonical f) i)
  exact replay

theorem all_constant_poly : ComputableInPolyTime allConstant Ws B := by
  exact allWithInput (test:=fun (_ : WeightedFormula) (r : WeightedRow)=>r.1.isEmpty)
    (id' (encIn:=Ws)) ((listIsEmpty' L).comp (snd Ws W).fst')

theorem debit_poly : ComputableInPolyTime debit Ws I := by
  let selected := filterWithInput (test:=fun (_ : WeightedFormula) r=>r.1.isEmpty)
    (id' (encIn:=Ws)) ((listIsEmpty' L).comp (snd Ws W).fst')
  exact intBin_sum.comp ((map (snd R I)).comp selected)

theorem valid_poly : ComputableInPolyTime valid Ws B := by
  exact allWithInput (test:=fun (_ : WeightedFormula) (r : WeightedRow)=>decide (0≤r.2))
    (id' (encIn:=Ws)) (intBin_le' (const 0) (snd Ws W).snd')

theorem solve_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>solve p.1 p.2)
    (encPair Ws I) (encOption B) := by
  let f := fst Ws I
  let t := snd Ws I
  let out := run_poly.comp f
  let d := debit_poly.comp out
  let complete := all_constant_poly.comp out
  let result := (optionSome B).comp (intBin_le' d t)
  refine ((valid_poly.comp f).ite (complete.ite result ((intBin_lt' t d).ite
    (const (encOut:=encOption B) (some false)) (const none))) (const none)).of_enc_eq ?_
  intro p
  simp [solve,Function.comp_apply]

#print axioms canonical_size
#print axioms reduce_size
#print axioms run_poly
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted

