import ResidualColourNeighbourhoodBoundaryNAEWeightedTripleNonnegative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative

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
private abbrev X := encPair W (encPair W W)
private abbrev Y := encPair Ws N
private abbrev M := encPair R (encPair R I)
private abbrev D := encPair R (encPair R (encPair I I))
private abbrev J := encPair L U

private theorem literal_flip_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem indexed_mismatch (base tail : Row) (w : Int) :
    (tail.zipIdx.map fun p=>(base++tail.take p.2++[opposite p.1],w))=firstMismatch base tail w := by
  induction tail generalizing base with
  | nil => rfl
  | cons l ls ih =>
    rw [List.zipIdx_cons',List.map_cons,List.map_map]
    simp only [List.take_zero,List.append_nil]
    have next := ih (base++[l])
    simp only [List.append_assoc,List.singleton_append] at next
    simp [firstMismatch,←next,List.append_assoc]

theorem first_mismatch_poly : ComputableInPolyTime
    (fun p : Row×Row×Int=>firstMismatch p.1 p.2.1 p.2.2) M Ws := by
  let tail := (snd R (encPair R I)).fst'
  let frame := fst M J
  let idx := snd M J
  let before := listTakeWithInput frame.snd'.fst' idx.snd'
  let front := listAppend' frame.fst' before
  let last := cons' (literal_flip_poly.comp idx.fst') (const (encOut:=R) [])
  let emit := (listAppend' front last).prod frame.snd'.snd'
  refine (mapWithInput (f:=fun (p : Row×Row×Int) (j : Lit×Nat)=>
      (p.1++p.2.1.take j.2++[opposite j.1],p.2.2)) ((zipIdx L).comp tail) emit).of_enc_eq ?_
  intro p
  exact congrArg Ws (indexed_mismatch p.1 p.2.1 p.2.2).symm

theorem difference_poly : ComputableInPolyTime
    (fun p : Row×Row×Int×Int=>difference p.1 p.2.1 p.2.2.1 p.2.2.2) D Ws := by
  let base := fst R (encPair R (encPair I I))
  let tail := (snd R (encPair R (encPair I I))).fst'
  let weights := (snd R (encPair R (encPair I I))).snd'
  let first := base.prod (intBin_sub' weights.fst' weights.snd')
  exact cons' first (first_mismatch_poly.comp (base.prod (tail.prod weights.snd')))

private theorem weight_min_poly : ComputableInPolyTime (fun p : Int×Int=>min p.1 p.2) (encPair I I) I := by
  let a := fst I I
  let b := snd I I
  refine ((intBin_le' a b).ite a b).of_enc_eq ?_
  intro p
  by_cases h : p.1 ≤ p.2
  · simp [h]
  · simp [h,le_of_not_ge]

private theorem piece_poly : ComputableInPolyTime
    (fun p : WeightedRow×WeightedRow×WeightedRow=>difference (crossRow p.1.1 p.2.1.1)
      (p.2.2.1.map opposite) (min p.1.2 p.2.1.2) (excess p.1.2 p.2.1.2 p.2.2.2)) X Ws := by
  let r := fst W (encPair W W)
  let s := (snd W (encPair W W)).fst'
  let t := (snd W (encPair W W)).snd'
  let front := listAppend' r.fst' ((map literal_flip_poly).comp s.fst')
  let ext := (map literal_flip_poly).comp t.fst'
  let w := weight_min_poly.comp (r.snd'.prod s.snd')
  let c := excess_poly.comp (r.snd'.prod (s.snd'.prod t.snd'))
  exact difference_poly.comp (front.prod (ext.prod (w.prod c)))

theorem positive_summary_poly : ComputableInPolyTime
    (fun p : WeightedRow×WeightedRow×WeightedRow=>positiveSummary p.1 p.2.1 p.2.2) X Ws := by
  let r := fst W (encPair W W)
  let s := (snd W (encPair W W)).fst'
  let t := (snd W (encPair W W)).snd'
  exact listAppend' piece_poly (listAppend' (piece_poly.comp (s.prod (t.prod r)))
    (piece_poly.comp (t.prod (r.prod s))))

attribute [local irreducible] canonical hits rest valid orient positiveSummary

theorem attempt_positive_poly :
    ComputableInPolyTime (fun p : WeightedFormula×Nat=>attemptPositive p.1 p.2) Y (encOption Ws) := by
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
  let result := (optionSome Ws).comp (listAppend' (positive_summary_poly.comp (r.prod (s.prod t))) ext)
  refine ((bool_and' (valid_poly.comp f) (beq n (const 3))).ite result (const (encOut:=encOption Ws) none)).of_enc_eq ?_
  rintro ⟨f,v⟩
  by_cases good : valid f=true
  · cases h : hits (canonical f) v with
    | nil => simp [attemptPositive,Function.comp_apply,good,h]
    | cons r rs =>
      rcases rs with _ | ⟨s,_ | ⟨t,_ | ⟨q,qs⟩⟩⟩ <;>
        simp [attemptPositive,Function.comp_apply,good,h,List.getD]
  · simp [attemptPositive,Function.comp_apply,good]

#print axioms first_mismatch_poly
#print axioms difference_poly
#print axioms positive_summary_poly
#print axioms attempt_positive_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative

