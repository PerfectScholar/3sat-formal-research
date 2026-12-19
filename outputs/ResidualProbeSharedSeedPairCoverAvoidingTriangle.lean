import ResidualProbeSharedSeedPairCoverAvoidingEdge

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.AvoidingTriangle

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open DoubleCover.Tie.FixedPoint (Adjoins)
open FactoredRewrite.Partial.Closure

abbrev Triangle := Nat × Nat × Nat

def triangles (g : Edges) : List Triangle :=
  let names := vertices g
  names.flatMap fun a =>
    (names.filter fun b => decide (a < b) && adjacent g a b).flatMap fun b =>
      (names.filter fun c => decide (b < c) && adjacent g a c &&
        adjacent g b c).map fun c => (a,b,c)

theorem mem_triangles {g : Edges} {a b c : Nat} :
    (a,b,c) ∈ triangles g ↔
      a ∈ vertices g ∧ b ∈ vertices g ∧ c ∈ vertices g ∧
      a < b ∧ b < c ∧ Adjoins g a b ∧ Adjoins g a c ∧ Adjoins g b c := by
  simp only [triangles,List.mem_flatMap,List.mem_filter,List.mem_map,Bool.and_eq_true,
    decide_eq_true_eq,WeightedTwins.adjacent_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨_,aMem,_,⟨bMem,ab,edgeAB⟩,_,⟨cMem,⟨bc,edgeAC⟩,edgeBC⟩,rfl,rfl,rfl⟩
    exact ⟨aMem,bMem,cMem,ab,bc,edgeAB,edgeAC,edgeBC⟩
  · rintro ⟨aMem,bMem,cMem,ab,bc,edgeAB,edgeAC,edgeBC⟩
    exact ⟨a,aMem,b,⟨bMem,ab,edgeAB⟩,c,⟨cMem,⟨bc,edgeAC⟩,edgeBC⟩,rfl,rfl,rfl⟩

def trianglePrice (table : Edges) (t : Triangle) : Nat :=
  let a := readWeight table t.1
  let b := readWeight table t.2.1
  let c := readWeight table t.2.2
  min (a+b) (min (a+c) (b+c))

def contribution (t : Triangle) (price x : Nat) : Nat :=
  if x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 then 0 else price

theorem contribution_le (t : Triangle) (price x : Nat) : contribution t price x ≤ price := by
  unfold contribution
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

-- Store a maximizing triangle, its price, and the maxima avoiding each of its labels.
abbrev Summary := Triangle × Nat × Nat × Nat × Nat

def empty : Summary := ((0,0,0),0,0,0,0)
def top (s : Summary) : Nat := s.2.1

def avoiding (s : Summary) (x : Nat) : Nat :=
  if x = s.1.1 then s.2.2.1
  else if x = s.1.2.1 then s.2.2.2.1
  else if x = s.1.2.2 then s.2.2.2.2
  else top s

def observe (s : Summary) (t : Triangle) (price : Nat) : Summary :=
  if top s < price then
    (t,price,avoiding s t.1,avoiding s t.2.1,avoiding s t.2.2)
  else
    let save := fun x => max (avoiding s x) (contribution t price x)
    (s.1,top s,save s.1.1,save s.1.2.1,save s.1.2.2)

def summarize (q : WeightedQuery) : Summary :=
  (triangles q.1.1).foldl (fun s t => observe s t (trianglePrice q.1.2 t)) empty

theorem top_observe (s : Summary) (t : Triangle) (price : Nat) :
    top (observe s t price) = max (top s) price := by
  by_cases rises : top s < price
  · rw [observe,ite_eq_left rises]
    exact (max_eq_right rises.le).symm
  · rw [observe,ite_eq_right rises]
    exact (max_eq_left (Nat.le_of_not_gt rises)).symm

theorem avoiding_observe (s : Summary) (t : Triangle) (price x : Nat)
    (bounded : ∀ v, avoiding s v ≤ top s) :
    avoiding (observe s t price) x = max (avoiding s x) (contribution t price x) := by
  by_cases rises : top s < price
  · rw [observe,ite_eq_left rises]
    by_cases first : x = t.1
    · subst x
      simp [avoiding,contribution]
    · by_cases second : x = t.2.1
      · subst x
        simp [avoiding,contribution,first]
      · by_cases third : x = t.2.2
        · subst x
          simp [avoiding,contribution,first,second]
        · have le := (bounded x).trans rises.le
          simp only [avoiding,top] at le ⊢
          simp only [first,second,third,ite_false,contribution,or_self,max_eq_right le]
  · rw [observe,ite_eq_right rises]
    by_cases first : x = s.1.1
    · subst x
      conv_lhs => unfold avoiding
      rw [ite_eq_left rfl]
      rfl
    · by_cases second : x = s.1.2.1
      · subst x
        conv_lhs => unfold avoiding
        rw [ite_eq_right first,ite_eq_left rfl]
        rfl
      · by_cases third : x = s.1.2.2
        · subst x
          conv_lhs => unfold avoiding
          rw [ite_eq_right first,ite_eq_right second,ite_eq_left rfl]
          rfl
        · have le := (contribution_le t price x).trans (Nat.le_of_not_gt rises)
          simp only [avoiding,first,second,third,ite_false]
          exact (max_eq_left le).symm

private def IsMaximum (rows : List Triangle) (price : Triangle → Nat) (value : Nat) : Prop :=
  (∀ t ∈ rows, price t ≤ value) ∧ ∀ b, (∀ t ∈ rows, price t ≤ b) → value ≤ b

private theorem maximum_empty (price : Triangle → Nat) : IsMaximum [] price 0 :=
  ⟨by simp,fun _ _ => Nat.zero_le _⟩

private theorem maximum_push {rows : List Triangle} {price : Triangle → Nat} {value : Nat}
    (prior : IsMaximum rows price value) (t : Triangle) :
    IsMaximum (rows ++ [t]) price (max value (price t)) := by
  refine ⟨?_,?_⟩
  · intro row mem
    rcases List.mem_append.mp mem with old | new
    · exact (prior.1 row old).trans (le_max_left ..)
    · have same := List.mem_singleton.mp new
      exact same ▸ le_max_right ..
  · intro b upper
    exact max_le (prior.2 b fun row mem => upper row (List.mem_append_left _ mem))
      (upper t (List.mem_append_right _ (List.mem_singleton_self t)))

private theorem summary_maxima (table : Edges) (rows : List Triangle) :
    let state := rows.foldl (fun s t => observe s t (trianglePrice table t)) empty
    IsMaximum rows (trianglePrice table) (top state) ∧
      ∀ x, IsMaximum rows (fun t => contribution t (trianglePrice table t) x) (avoiding state x) := by
  induction rows using List.reverseRecOn with
  | nil =>
    refine ⟨maximum_empty _,?_⟩
    intro x
    have zero : avoiding empty x = 0 := by
      by_cases same : x = 0 <;> simp [empty,avoiding,top,same]
    rw [List.foldl_nil,zero]
    exact maximum_empty _
  | append_singleton before t ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    have bounded (x : Nat) : avoiding
        (before.foldl (fun s t => observe s t (trianglePrice table t)) empty) x ≤
        top (before.foldl (fun s t => observe s t (trianglePrice table t)) empty) :=
      (ih.2 x).2 _ fun row mem => (contribution_le ..).trans (ih.1.1 row mem)
    refine ⟨?_,fun x => ?_⟩
    · rw [top_observe]
      exact maximum_push ih.1 t
    · rw [avoiding_observe _ _ _ _ bounded]
      exact maximum_push (ih.2 x) t

theorem avoidance_is_maximum (q : WeightedQuery) (x : Nat) :
    (∀ t ∈ triangles q.1.1,
      contribution t (trianglePrice q.1.2 t) x ≤ avoiding (summarize q) x) ∧
    ∀ b, (∀ t ∈ triangles q.1.1, contribution t (trianglePrice q.1.2 t) x ≤ b) →
      avoiding (summarize q) x ≤ b :=
  (summary_maxima q.1.2 (triangles q.1.1)).2 x

private theorem hits_adjoining {g : Edges} {s : Finset Nat} (hit : edgeCover g s)
    {a b : Nat} (edge : Adjoins g a b) : a ∈ s ∨ b ∈ s :=
  edge.elim (hit (a,b)) (fun rev => (hit (b,a) rev).symm)

theorem cover_contains_pair {g : Edges} {s : Finset Nat} {t : Triangle}
    (hit : edgeCover g s) (triangle : t ∈ triangles g) :
    (t.1 ∈ s ∧ t.2.1 ∈ s) ∨ (t.1 ∈ s ∧ t.2.2 ∈ s) ∨ (t.2.1 ∈ s ∧ t.2.2 ∈ s) := by
  obtain ⟨_,_,_,_,_,ab,ac,bc⟩ := mem_triangles.mp triangle
  by_cases first : t.1 ∈ s
  · exact (hits_adjoining hit bc).elim (fun second => .inl ⟨first,second⟩)
      (fun third => .inr (.inl ⟨first,third⟩))
  · exact .inr (.inr ⟨(hits_adjoining hit ab).resolve_left first,
      (hits_adjoining hit ac).resolve_left first⟩)

theorem remaining_cost_ge_contribution {q : WeightedQuery} {s : Finset Nat} {t : Triangle}
    (hit : edgeCover q.1.1 s) (triangle : t ∈ triangles q.1.1) (x : Nat) :
    contribution t (trianglePrice q.1.2 t) x ≤ CoverPlateau.score q.1.2 (s.erase x) := by
  unfold contribution
  split
  · exact Nat.zero_le _
  · rename_i misses
    have price {a b : Nat} (ab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s)
        (ax : a ≠ x) (bx : b ≠ x) :
        readWeight q.1.2 a + readWeight q.1.2 b ≤ CoverPlateau.score q.1.2 (s.erase x) := by
      have included : ({a,b} : Finset Nat) ⊆ s.erase x := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hb'
        · exact Finset.mem_erase.mpr ⟨ax,ha⟩
        · have same := Finset.mem_singleton.mp hb'
          exact same ▸ Finset.mem_erase.mpr ⟨bx,hb⟩
      simpa only [CoverPlateau.score,Finset.sum_pair ab] using
        Finset.sum_le_sum_of_subset (f := readWeight q.1.2) included
    obtain ⟨_,_,_,ab,bc,_,_,_⟩ := mem_triangles.mp triangle
    have ax : t.1 ≠ x := fun eq => misses (.inl eq.symm)
    have bx : t.2.1 ≠ x := fun eq => misses (.inr (.inl eq.symm))
    have cx : t.2.2 ≠ x := fun eq => misses (.inr (.inr eq.symm))
    rcases cover_contains_pair hit triangle with ⟨a,b⟩ | ⟨a,c⟩ | ⟨b,c⟩
    · exact (min_le_left ..).trans (price ab.ne a b ax bx)
    · exact ((min_le_right ..).trans (min_le_left ..)).trans
        (price (ab.trans bc).ne a c ax cx)
    · exact ((min_le_right ..).trans (min_le_right ..)).trans (price bc.ne b c bx cx)

def excluded (q : WeightedQuery) : List Nat :=
  let edge := AvoidingEdge.summarize q
  let triangle := summarize q
  (vertices q.1.1).filter fun x =>
    decide (q.2 < readWeight q.1.2 x + max (AvoidingEdge.avoiding edge x) (avoiding triangle x))

theorem excluded_iff (q : WeightedQuery) (x : Nat) :
    x ∈ excluded q ↔ x ∈ AvoidingEdge.excluded q ∨
      x ∈ vertices q.1.1 ∧ ∃ t ∈ triangles q.1.1,
        x ≠ t.1 ∧ x ≠ t.2.1 ∧ x ≠ t.2.2 ∧ q.2 < readWeight q.1.2 x + trianglePrice q.1.2 t := by
  simp only [excluded,AvoidingEdge.excluded,List.mem_filter,decide_eq_true_eq]
  let cost := readWeight q.1.2 x
  let edge := AvoidingEdge.avoiding (AvoidingEdge.summarize q) x
  let tri := avoiding (summarize q) x
  change (_ ∧ q.2 < cost + max edge tri) ↔ (_ ∧ q.2 < cost + edge) ∨ _
  constructor
  · rintro ⟨active,unaffordable⟩
    by_cases single : q.2 < cost + edge
    · exact .inl ⟨active,single⟩
    · refine .inr ⟨active,?_⟩
      by_contra missing
      have bound : ∀ t ∈ triangles q.1.1, contribution t (trianglePrice q.1.2 t) x ≤ q.2 - cost := by
        intro t mem
        unfold contribution
        split
        · exact Nat.zero_le _
        · rename_i outside
          have payable : cost + trianglePrice q.1.2 t ≤ q.2 := Nat.le_of_not_gt fun over =>
            missing ⟨t,mem,fun same => outside (.inl same),
              fun same => outside (.inr (.inl same)),fun same => outside (.inr (.inr same)),over⟩
          omega
      have triBound : tri ≤ q.2 - cost := (avoidance_is_maximum q x).2 _ bound
      have : max edge tri ≤ q.2 - cost := max_le (by omega) triBound
      omega
  · rintro (⟨active,over⟩ | ⟨active,t,mem,a,b,c,over⟩)
    · exact ⟨active,over.trans_le (Nat.add_le_add_left (le_max_left ..) _)⟩
    · have lower : trianglePrice q.1.2 t ≤ tri := by
        simpa [contribution,a,b,c,tri] using (avoidance_is_maximum q x).1 t mem
      exact ⟨active,over.trans_le (Nat.add_le_add_left (lower.trans (le_max_right ..)) _)⟩

theorem excluded_unselected {q : WeightedQuery} {s : Finset Nat} {x : Nat}
    (hit : edgeCover q.1.1 s) (budget : CoverPlateau.score q.1.2 s ≤ q.2)
    (outside : x ∈ excluded q) : x ∉ s := by
  rcases (excluded_iff q x).mp outside with old | ⟨_,t,mem,a,b,c,over⟩
  · exact AvoidingEdge.excluded_unselected hit budget old
  · intro selected
    have splitCost : CoverPlateau.score q.1.2 (s.erase x) + readWeight q.1.2 x =
        CoverPlateau.score q.1.2 s := Finset.sum_erase_add _ _ selected
    have lower : trianglePrice q.1.2 t ≤ CoverPlateau.score q.1.2 (s.erase x) := by
      simpa [contribution,a,b,c] using remaining_cost_ge_contribution hit mem x
    omega

def forced (q : WeightedQuery) : List Nat := FixedPadding.neighborsOf q.1.1 (excluded q)

def peel (q : WeightedQuery) : WeightedQuery := FixedPadding.commitPeel q (forced q)

theorem peel_exact (q : WeightedQuery) : weightedWithin (peel q) ↔ weightedWithin q := by
  apply FixedPadding.commitPeel_exact ((List.nodup_dedup _).filter _)
  intro s hit budget x hx
  have included := List.mem_toFinset.mp hx
  change x ∈ FixedPadding.neighborsOf q.1.1 (excluded q) at included
  simp only [FixedPadding.neighborsOf,List.mem_filter,List.any_eq_true,WeightedTwins.adjacent_iff] at included
  obtain ⟨_,y,hy,link⟩ := included
  have out := excluded_unselected hit budget hy
  exact link.elim (fun edge => (hit (x,y) edge).resolve_right out)
    (fun edge => (hit (y,x) edge).resolve_left out)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.AvoidingTriangle
