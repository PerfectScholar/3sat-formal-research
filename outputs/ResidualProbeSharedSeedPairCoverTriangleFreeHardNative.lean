import ResidualProbeSharedSeedPairCoverTriangleFreeHard

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.TriangleFreeHard

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin readWeight encWeightedQuery)
open DoubleCover.Tie.FixedPoint (within)
open FactoredRewrite.Partial.Closure

def unitQuery (q : FixedPadding.Query) : WeightedQuery :=
  ((q.1,(vertices q.1).map (fun x => (x,1))),q.2)

theorem unit_weight {q : FixedPadding.Query} {x : Nat} (active : x ∈ vertices q.1) :
    readWeight (unitQuery q).1.2 x = 1 :=
  FixedPadding.read_tabulated active

private theorem restrict_cover {g : Edges} {s : Finset Nat} (hit : edgeCover g s) :
    edgeCover g (s ∩ (vertices g).toFinset) := by
  intro e mem
  exact (hit e mem).imp
    (fun left => Finset.mem_inter.mpr ⟨left,List.mem_toFinset.mpr
      (vertices_iff.mpr ⟨e,mem,.inl rfl⟩)⟩)
    (fun right => Finset.mem_inter.mpr ⟨right,List.mem_toFinset.mpr
      (vertices_iff.mpr ⟨e,mem,.inr rfl⟩)⟩)

private theorem unit_cost {q : FixedPadding.Query} {s : Finset Nat}
    (active : s ⊆ (vertices q.1).toFinset) : (∑ x ∈ s, readWeight (unitQuery q).1.2 x) = s.card := by
  rw [Finset.sum_congr rfl (fun x hx => unit_weight (List.mem_toFinset.mp (active hx)))]
  simp

theorem unit_exact (q : FixedPadding.Query) : weightedWithin (unitQuery q) ↔ DoubleCover.Tie.FixedPoint.within q := by
  constructor
  · rintro ⟨s,hit,budget⟩
    let t := s ∩ (vertices q.1).toFinset
    have smaller := (Finset.sum_le_sum_of_subset (f := readWeight (unitQuery q).1.2)
      (show t ⊆ s from Finset.inter_subset_left)).trans budget
    rw [unit_cost (q := q) (s := t) Finset.inter_subset_right] at smaller
    exact ⟨t,restrict_cover hit,smaller⟩
  · rintro ⟨s,hit,budget⟩
    let t := s ∩ (vertices q.1).toFinset
    have smaller : t.card ≤ q.2 := (Finset.card_le_card Finset.inter_subset_left).trans budget
    refine ⟨t,restrict_cover hit,?_⟩
    rwa [unit_cost (q := q) (s := t) Finset.inter_subset_right]

def pad (q : FixedPadding.Query) : WeightedQuery :=
  unitQuery (graphFrom 0 q.1,q.2+2*q.1.length)

theorem pad_exact (q : FixedPadding.Query) : weightedWithin (pad q) ↔ DoubleCover.Tie.FixedPoint.within q :=
  (unit_exact _).trans (graph_exact 0 q)

def FixedPoint (q : WeightedQuery) : Prop :=
  AvoidingTriangle.triangles q.1.1 = [] ∧ AvoidingTriangle.excluded q = [] ∧
    ∀ x ∈ vertices q.1.1, readWeight q.1.2 x = 1

theorem pad_fixed (q : FixedPadding.Query) : FixedPoint (pad q) := by
  have noTriangle : AvoidingTriangle.triangles (pad q).1.1 = [] := no_triangles 0 q.1
  have price (x : Nat) (live : x ∈ vertices (pad q).1.1) : readWeight (pad q).1.2 x = 1 :=
    unit_weight live
  refine ⟨noTriangle,?_,price⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x excluded
  rcases (AvoidingTriangle.excluded_iff (pad q) x).mp excluded with old | ⟨_,t,triangle,_⟩
  · obtain ⟨live,spent⟩ := (AvoidingEdge.excluded_iff (pad q) x).mp old
    have nonempty : q.1 ≠ [] := by
      intro empty
      simp [pad,unitQuery,empty,graphFrom,vertices] at live
    have length : 0 < q.1.length := List.length_pos_iff.mpr nonempty
    have enough : 2 ≤ (pad q).2 := by
      change 2 ≤ q.2+2*q.1.length
      omega
    rw [price x live] at spent
    rcases spent with single | ⟨e,he,_,_,more⟩
    · omega
    · have a := price e.1 (vertices_iff.mpr ⟨e,he,.inl rfl⟩)
      have b := price e.2 (vertices_iff.mpr ⟨e,he,.inr rfl⟩)
      simp only [AvoidingEdge.edgePrice,a,b,min_self] at more
      omega
  · exact List.not_mem_nil (noTriangle ▸ triangle)

theorem peel_fixed (q : FixedPadding.Query) : AvoidingTriangle.peel (pad q) = pad q := by
  have none := (pad_fixed q).2.1
  simp [AvoidingTriangle.peel,AvoidingTriangle.forced,none,FixedPadding.neighborsOf,
    FixedPadding.commitPeel,Pivot.drop,CoverPlateau.listScore]

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev I := encPair Es N
private abbrev W := encWeightedQuery

set_option maxHeartbeats 1250000

theorem home_poly : ComputableInPolyTime home N N :=
  binary_mul' (const 5) id'

theorem path_poly : ComputableInPolyTime (fun p : (Nat × Nat) × Nat => path p.2 p.1)
    (encPair E N) Es := by
  let row := fst E N
  let base := binary_mul' (const 5) (snd E N)
  let a := home_poly.comp row.fst'
  let b := home_poly.comp row.snd'
  let p₁ := binary_add' base (const 1)
  let p₂ := binary_add' base (const 2)
  let p₃ := binary_add' base (const 3)
  let p₄ := binary_add' base (const 4)
  exact cons' (a.prod p₁) (cons' (p₁.prod p₂)
    (cons' (p₂.prod p₃) (cons' (p₃.prod p₄) (cons' (p₄.prod b) (const [])))))

theorem graph_poly : ComputableInPolyTime (graphFrom 0) Es Es := by
  let row := snd Es (encPair E encUnary)
  exact flatMapWithInput (f := fun (_ : Edges) (p : (Nat × Nat) × Nat) => path p.2 p.1) (zipIdx E)
    (path_poly.comp (row.fst'.prod (unary_to_binary.comp row.snd')))

theorem unit_poly : ComputableInPolyTime unitQuery I W := by
  let g := fst Es N
  let rows := (map ((id' (encIn := N)).prod (const (encOut := N) 1))).comp (vertices_poly.comp g)
  exact (g.prod rows).prod (snd Es N)

theorem pad_poly : ComputableInPolyTime pad I W := by
  let g := fst Es N
  let count := unary_to_binary.comp ((length_list E).comp g)
  let cost := binary_add' (snd Es N) (binary_mul' (const 2) count)
  exact unit_poly.comp ((graph_poly.comp g).prod cost)

def FixedCover : Set WeightedQuery := {q | FixedPoint q ∧ weightedWithin q}

theorem vertex_cover_to_fixed :
    PolyTimeReducible encVertexCoverInstance W VertexCover FixedCover := by
  let reduce := DoubleCover.Tie.FixedPoint.reduce
  refine ⟨pad ∘ reduce,pad_poly.comp DoubleCover.Tie.FixedPoint.reduce_poly,fun q => ?_⟩
  have answer := (pad_exact (reduce q)).trans (DoubleCover.Tie.FixedPoint.reduce_correct q)
  exact answer.symm.trans ⟨fun yes => ⟨pad_fixed _,yes⟩,And.right⟩

theorem fixed_cover_npHard : NPHard W FixedCover :=
  VertexCover_npComplete.2.trans vertex_cover_to_fixed

theorem P_eq_NP_of_fixed_solver (ask : WeightedQuery → Bool) (time : ComputableInPolyTime ask W B)
    (correct : ∀ q, FixedPoint q → (ask q = true ↔ weightedWithin q)) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  apply VertexCover_npComplete.P_eq_NP_of_mem_P _ enc
  let reduce := DoubleCover.Tie.FixedPoint.reduce
  refine ⟨ask ∘ pad ∘ reduce,time.comp (pad_poly.comp DoubleCover.Tie.FixedPoint.reduce_poly),fun q => ?_⟩
  exact ((correct _ (pad_fixed (reduce q))).trans
    ((pad_exact _).trans (DoubleCover.Tie.FixedPoint.reduce_correct q))).symm

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.TriangleFreeHard
