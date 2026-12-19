import ResidualProbeSharedSeedPairCoverRookLayout
import CslibFrontier.Algorithms.WordRAM.Hungarian.Instance
import Mathlib.Logic.Equiv.Fintype

/-! Zero-weight unused pairs extend a partial matching to a square assignment. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookLayout

open Cslib.Logic.PL Cslib.Complexity
open Cslib.Algorithms.Lean.MaxFlow
open TwinQuotient (WeightedQuery readWeight weightedWithin)

abbrev Model := Cslib.Algorithms.WordRAM.Hungarian.Instance
abbrev Point (cs : Layout) := Fin cs.length × Fin cs.length

def byPlace (cs : Layout) (position : Nat × Nat) : Option Cell :=
  cs.find? fun a => a.2 == position

def scoreAt (weights : Edges) (cs : Layout) (position : Nat × Nat) : Nat :=
  ((byPlace cs position).map (fun c => readWeight weights c.1)).getD 0

def pointKeys {cs : Layout} (p : Point cs) : Nat × Nat := (p.1.val,p.2.val)

abbrev assignment (weights : Edges) (cs : Layout) : Model :=
  ⟨cs.length,fun p : Point cs => -((scoreAt weights cs (pointKeys p)) : Int)⟩

def optimum (weights : Edges) (cs : Layout) : Nat :=
  (assignment weights cs).encodedMinCost / 2

theorem scoreAt_of_mem (weights : Edges) {cs : Layout} (good : Good cs) {a : Cell} (ha : a ∈ cs) :
    scoreAt weights cs a.2 = readWeight weights a.1 := by
  unfold scoreAt
  cases found : byPlace cs a.2 with
  | none =>
    have missing := List.find?_eq_none.mp found a ha
    simp at missing
  | some b =>
    have hb := List.mem_of_find?_eq_some found
    have equal := beq_iff_eq.mp (List.find?_some (p := fun c : Cell => c.2 == a.2) found)
    have same := place_unique good hb ha equal
    simp [same]

theorem scoreAt_le_total (weights : Edges) {cs : Layout} (good : Good cs) (p : Nat × Nat) :
    scoreAt weights cs p ≤ total weights cs := by
  unfold scoreAt
  cases found : byPlace cs p with
  | none => simp
  | some a =>
    have inside : a.1 ∈ (labels cs).toFinset :=
      List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_of_find?_eq_some found))
    rw [Option.map_some,Option.getD_some,← total_labels _ good]
    exact Finset.single_le_sum (f := readWeight weights) (fun _ _ => Nat.zero_le _) inside

private def pointOf {cs : Layout} (good : Good cs) {a : Cell} (ha : a ∈ cs) : Point cs :=
  (⟨a.2.1,(good.2.2 a ha).1⟩,⟨a.2.2,(good.2.2 a ha).2⟩)

private def embedding {cs : Layout} (good : Good cs) {m : Finset Cell} (inside : m ⊆ cs.toFinset)
    (c : {c // c ∈ m}) : Point cs :=
  pointOf good (List.mem_toFinset.mp (inside c.2))

private theorem embedding_inj {cs : Layout} (good : Good cs) {m : Finset Cell} (inside : m ⊆ cs.toFinset) :
    Function.Injective (embedding good inside) := by
  intro a b eq
  apply Subtype.ext
  exact place_unique good (List.mem_toFinset.mp (inside a.2)) (List.mem_toFinset.mp (inside b.2))
    (congrArg pointKeys eq)

private theorem gain_image (weights : Edges) {cs : Layout} (good : Good cs) {m : Finset Cell}
    (inside : m ⊆ cs.toFinset) :
    (∑ p ∈ m.attach.image (embedding good inside), scoreAt weights cs (pointKeys p)) = gain weights m := by
  rw [Finset.sum_image (fun _ _ _ _ eq => embedding_inj good inside eq),gain,← Finset.sum_attach m]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact scoreAt_of_mem weights good (List.mem_toFinset.mp (inside a.2))

private theorem extends_to_permutation {cs : Layout} (good : Good cs) {m : Finset Cell}
    (legal : Matching cs m) :
    ∃ σ : Equiv.Perm (Fin cs.length), m.attach.image (embedding good legal.1) ⊆ permMatching σ := by
  classical
  let first := fun c : {c // c ∈ m} => (embedding good legal.1 c).1
  let second := fun c : {c // c ∈ m} => (embedding good legal.1 c).2
  have firstInj : Function.Injective first := by
    intro a b same
    apply Subtype.ext
    exact legal.2 a.1 a.2 b.1 b.2 (.inl (congrArg Fin.val same))
  have secondInj : Function.Injective second := by
    intro a b same
    apply Subtype.ext
    exact legal.2 a.1 a.2 b.1 b.2 (.inr (congrArg Fin.val same))
  let leftEquiv := Equiv.ofInjective first firstInj
  let rightEquiv := Equiv.ofInjective second secondInj
  let bijection := leftEquiv.symm.trans rightEquiv
  refine ⟨bijection.extendSubtype,?_⟩
  intro p hp
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
  apply mem_permMatching.mpr
  change bijection.extendSubtype (first a) = second a
  rw [Equiv.extendSubtype_apply_of_mem bijection _ ⟨a,rfl⟩]
  have h : (⟨first a,⟨a,rfl⟩⟩ : Set.range first) = leftEquiv a := rfl
  rw [h]
  change (rightEquiv (leftEquiv.symm (leftEquiv a))).val = second a
  rw [Equiv.symm_apply_apply]
  rfl

private noncomputable def projected (cs : Layout) (M : Finset (Point cs)) : Finset Cell :=
  cs.toFinset.filter fun c => M.toList.any fun p => pointKeys p == c.2

private theorem projected_mem {cs : Layout} {M : Finset (Point cs)} {a : Cell} :
    a ∈ projected cs M ↔ a ∈ cs ∧ ∃ p ∈ M, pointKeys p = a.2 := by
  simp [projected,List.any_eq_true]

private theorem projected_legal {cs : Layout} (good : Good cs) {M : Finset (Point cs)}
    (legal : IsMatching (fun _ => true) M) : Matching cs (projected cs M) := by
  refine ⟨fun a ha => List.mem_toFinset.mpr (projected_mem.mp ha).1,?_⟩
  intro a ha b hb shared
  obtain ⟨hereA,p,hp,placedA⟩ := projected_mem.mp ha
  obtain ⟨hereB,q,hq,placedB⟩ := projected_mem.mp hb
  apply place_unique good hereA hereB
  have first : p.1.val = a.2.1 := congrArg Prod.fst placedA
  have second : q.1.val = b.2.1 := congrArg Prod.fst placedB
  have other : p.2.val = a.2.2 := congrArg Prod.snd placedA
  have last : q.2.val = b.2.2 := congrArg Prod.snd placedB
  rcases shared with row | col
  · have same : p.1 = q.1 := Fin.ext (first.trans (row.trans second.symm))
    have sameR := legal.2.1 p.1 p.2 q.2 hp (same.symm ▸ hq)
    exact Prod.ext row (other.symm.trans ((congrArg Fin.val sameR).trans last))
  · have same : p.2 = q.2 := Fin.ext (other.trans (col.trans last.symm))
    have sameL := legal.2.2 p.1 q.1 p.2 hp (same.symm ▸ hq)
    exact Prod.ext (first.symm.trans ((congrArg Fin.val sameL).trans second)) col

private theorem projected_gain (weights : Edges) {cs : Layout} (good : Good cs) {M : Finset (Point cs)}
    (legal : IsMatching (fun _ => true) M) :
    gain weights (projected cs M) = ∑ p ∈ M, scoreAt weights cs (pointKeys p) := by
  let chosen := projected cs M
  let into := (projected_legal good legal).1
  let seen := chosen.attach.image (embedding good into)
  have seenInside : seen ⊆ M := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_,q,hq,same⟩ := projected_mem.mp a.2
    have equals : q = embedding good into a :=
      Prod.ext (Fin.ext (congrArg Prod.fst same)) (Fin.ext (congrArg Prod.snd same))
    exact equals ▸ hq
  have missing (p : Point cs) (hp : p ∈ M) (absent : p ∉ seen) : scoreAt weights cs (pointKeys p) = 0 := by
    cases found : byPlace cs (pointKeys p) with
    | none => simp [scoreAt,found]
    | some a =>
      have belongs := List.mem_of_find?_eq_some found
      have eq := beq_iff_eq.mp (List.find?_some (p := fun c : Cell => c.2 == pointKeys p) found)
      have taken : a ∈ chosen := projected_mem.mpr ⟨belongs,p,hp,eq.symm⟩
      let sub : {c // c ∈ chosen} := ⟨a,taken⟩
      have equals : embedding good into sub = p :=
        Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))
      exact (absent (Finset.mem_image.mpr ⟨sub,Finset.mem_attach _ _,equals⟩)).elim
  rw [← gain_image weights good into]
  exact Finset.sum_subset seenInside missing

private theorem cost_formula (weights : Edges) (cs : Layout) (M : Finset (Point cs)) :
    matchingCost (assignment weights cs).cost M = -((∑ p ∈ M, scoreAt weights cs (pointKeys p) : Nat) : Int) := by
  simp [matchingCost,assignment,Finset.sum_neg_distrib]

theorem optimum_spec (weights : Edges) (cs : Layout) (good : Good cs) :
    (∃ m, Matching cs m ∧ gain weights m = optimum weights cs) ∧
      ∀ m, Matching cs m → gain weights m ≤ optimum weights cs := by
  let inst := assignment weights cs
  let M : Finset (Point cs) := (hungarian inst.cost).matching
  have minimum : IsMinCostPerfectMatching (fun _ => true) inst.cost M := (hungarian_correct inst.cost).1
  have score : optimum weights cs = gain weights (projected cs M) := by
    unfold optimum Cslib.Algorithms.WordRAM.Hungarian.Instance.encodedMinCost
    rw [Cslib.WordRAM.Signed.encode_div_two,cost_formula,Int.natAbs_neg,Int.natAbs_natCast]
    exact (projected_gain weights good minimum.1.1).symm
  refine ⟨⟨projected cs M,projected_legal good minimum.1.1,score.symm⟩,?_⟩
  intro m legal
  obtain ⟨σ,subset⟩ := extends_to_permutation good legal
  have upper := minimum.2 (permMatching σ) (isPerfectMatching_permMatching σ)
  change matchingCost (assignment weights cs).cost M ≤ matchingCost (assignment weights cs).cost (permMatching σ) at upper
  rw [cost_formula,cost_formula,← projected_gain weights good minimum.1.1] at upper
  have lower := Finset.sum_le_sum_of_subset (f := fun p => scoreAt weights cs (pointKeys p)) subset
  rw [gain_image weights good legal.1] at lower
  omega

def decideDense (q : WeightedQuery) (cs : Layout) : Option Bool :=
  if check q.1.1 cs then some (decide (total q.1.2 cs ≤ optimum q.1.2 cs + q.2)) else none

theorem decideDense_exact {q : WeightedQuery} {cs : Layout} {b : Bool}
    (result : decideDense q cs = some b) : b = true ↔ weightedWithin q := by
  unfold decideDense at result
  split at result <;> rename_i h
  · rw [← Option.some.inj result,decide_eq_true_eq,weighted_reduction h]
    obtain ⟨⟨m,legal,score⟩,maximal⟩ := optimum_spec q.1.2 cs (check_good h)
    exact ⟨fun fits => ⟨m,legal,by omega⟩,fun ⟨s,ok,bound⟩ => by have := maximal s ok; omega⟩
  · contradiction

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookLayout
