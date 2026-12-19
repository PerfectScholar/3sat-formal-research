import ResidualColourNeighbourhoodBoundaryNAEWeightedTripleFusion

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev W := encPair R I
private abbrev Ws := encList W
private abbrev X := encPair W (encPair W W)
private abbrev U := encUnary
private abbrev Y := encPair Ws N

private theorem literal_flip_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem row_cross_poly :
    ComputableInPolyTime (fun p : Row×Row=>crossRow p.1 p.2) (encPair R R) R :=
  listAppend' (fst R R) ((map literal_flip_poly).comp (snd R R))

private theorem row_overlap_poly :
    ComputableInPolyTime (fun p : Row×Row×Row=>overlapRow p.1 p.2.1 p.2.2)
      (encPair R (encPair R R)) R := by
  let r := fst R (encPair R R)
  let s := (snd R (encPair R R)).fst'
  let t := (snd R (encPair R R)).snd'
  exact listAppend' (row_cross_poly.comp (r.prod s)) ((map literal_flip_poly).comp t)

private theorem weight_min_poly : ComputableInPolyTime (fun p : Int×Int=>min p.1 p.2) (encPair I I) I := by
  let a := fst I I
  let b := snd I I
  refine ((intBin_le' a b).ite a b).of_enc_eq ?_
  intro p
  by_cases h : p.1 ≤ p.2
  · simp [h]
  · simp [h,le_of_not_ge]

theorem excess_poly : ComputableInPolyTime (fun p : Int×Int×Int=>excess p.1 p.2.1 p.2.2)
    (encPair I (encPair I I)) I := by
  let a := fst I (encPair I I)
  let b := (snd I (encPair I I)).fst'
  let c := (snd I (encPair I I)).snd'
  exact intBin_sub' (intBin_add' (weight_min_poly.comp (a.prod b)) (weight_min_poly.comp (a.prod c)))
    (weight_min_poly.comp (a.prod (intBin_add' b c)))

private theorem pair_poly : ComputableInPolyTime
    (fun p : WeightedRow×WeightedRow=>(crossRow p.1.1 p.2.1,min p.1.2 p.2.2)) (encPair W W) W := by
  let r := fst W W
  let s := snd W W
  exact (row_cross_poly.comp (r.fst'.prod s.fst')).prod (weight_min_poly.comp (r.snd'.prod s.snd'))

private theorem overlap_poly : ComputableInPolyTime
    (fun p : WeightedRow×WeightedRow×WeightedRow=>
      (overlapRow p.1.1 p.2.1.1 p.2.2.1,-excess p.1.2 p.2.1.2 p.2.2.2)) X W := by
  let r := fst W (encPair W W)
  let s := (snd W (encPair W W)).fst'
  let t := (snd W (encPair W W)).snd'
  exact (row_overlap_poly.comp (r.fst'.prod (s.fst'.prod t.fst'))).prod
    (intBin_neg.comp (excess_poly.comp (r.snd'.prod (s.snd'.prod t.snd'))))

theorem summarized_poly : ComputableInPolyTime
    (fun p : WeightedRow×WeightedRow×WeightedRow=>summarized p.1 p.2.1 p.2.2) X Ws := by
  let r := fst W (encPair W W)
  let s := (snd W (encPair W W)).fst'
  let t := (snd W (encPair W W)).snd'
  let ab := pair_poly.comp (r.prod s)
  let ac := pair_poly.comp (r.prod t)
  let bc := pair_poly.comp (s.prod t)
  let ta := overlap_poly.comp (r.prod (s.prod t))
  let tb := overlap_poly.comp (s.prod (r.prod t))
  let tc := overlap_poly.comp (t.prod (r.prod s))
  exact cons' ab (cons' ac (cons' bc (cons' ta (cons' tb (cons' tc (const []))))))

theorem orient_poly : ComputableInPolyTime (fun p : Nat×WeightedRow=>orient p.1 p.2) (encPair N W) W := by
  let v := fst N W
  let r := snd N W
  let dummy := cons' (v.prod (const (encOut:=B) false)) (const (encOut:=R) [])
  exact (fused_poly.comp (v.prod (dummy.prod r.fst'))).prod r.snd'

attribute [local irreducible] canonical hits rest valid orient summarized

theorem attempt_poly :
    ComputableInPolyTime (fun p : WeightedFormula×Nat=>attempt p.1 p.2) Y (encOption Ws) := by
  let f := fst Ws N
  let v := snd Ws N
  let g := canonical_poly.comp f
  let frame := g.prod v
  let incident := hits_poly.comp frame
  let ext := rest_poly.comp frame
  let n := (length_list_binary W).comp incident
  let read := fun i : Nat=>listGetDWithInput incident (const (encOut:=U) i) (([],0):WeightedRow)
  let r := orient_poly.comp (v.prod (read 0))
  let s := orient_poly.comp (v.prod (read 1))
  let t := orient_poly.comp (v.prod (read 2))
  let result := (optionSome Ws).comp (listAppend' (summarized_poly.comp (r.prod (s.prod t))) ext)
  refine ((bool_and' (valid_poly.comp f) (beq n (const 3))).ite result (const (encOut:=encOption Ws) none)).of_enc_eq ?_
  rintro ⟨f,v⟩
  by_cases good : valid f=true
  · cases h : hits (canonical f) v with
    | nil => simp [attempt,Function.comp_apply,good,h]
    | cons r rs =>
      rcases rs with _ | ⟨s,_ | ⟨t,_ | ⟨q,qs⟩⟩⟩ <;>
        simp [attempt,Function.comp_apply,good,h,List.getD]
  · simp [attempt,Function.comp_apply,good]

private abbrev O := encOption B
private abbrev Os := encList O
private abbrev Z := encPair Ws I
private abbrev Q := encPair Z N

theorem try_at_poly : ComputableInPolyTime
    (fun p : (WeightedFormula×Int)×Nat=>tryAt p.1.1 p.1.2 p.2) Q O := by
  let frame := fst Z N
  let v := snd Z N
  let found := attempt_poly.comp (frame.fst'.prod v)
  let input := fst Q Ws
  let output := snd Q Ws
  let body := solve_poly.comp ((canonical_poly.comp output).prod input.fst'.snd')
  refine (optionElimWithInput
    (body:=fun p : (WeightedFormula×Int)×Nat=>fun g=>solve (canonical g) p.1.2)
    found (const (encOut:=O) none) body).of_enc_eq ?_
  intro p
  cases h : attempt p.1.1 p.2 <;> simp [tryAt,Function.comp_apply,h]

theorem replies_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>replies p.1 p.2) Z Os :=
  mapWithInput (f:=fun (p : WeightedFormula×Int) v=>tryAt p.1 p.2 v)
    (names_poly.comp (fst Ws I)) try_at_poly

theorem scan_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>scan p.1 p.2) Z O := by
  let xs := replies_poly
  exact (contains xs (const (encOut:=O) (some true))).ite (const (encOut:=O) (some true))
    ((contains xs (const (encOut:=O) (some false))).ite (const (encOut:=O) (some false)) (const none))

theorem solve_augmented_poly : ComputableInPolyTime
    (fun p : WeightedFormula×Int=>solveAugmented p.1 p.2) Z O := by
  let f := fst Ws I
  let t := snd Ws I
  let old := solve_poly
  let newer := scan_poly.comp ((run_poly.comp f).prod t)
  let body := optionElimWithInput (body:=fun (_ : WeightedFormula×Int) b=>some b)
    old newer ((optionSome B).comp (snd Z B))
  refine ((valid_poly.comp f).ite body (const (encOut:=O) none)).of_enc_eq ?_
  intro p
  by_cases good : valid p.1=true
  · cases h : solve p.1 p.2 <;> simp [solveAugmented,good,h,Function.comp_apply]
  · simp [solveAugmented,good,Function.comp_apply]

#print axioms excess_poly
#print axioms summarized_poly
#print axioms orient_poly
#print axioms attempt_poly
#print axioms try_at_poly
#print axioms scan_poly
#print axioms solve_augmented_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple

