import ModThreeResidueDenseCode

/-! On the encoded boards the only eligible pivots are the intended pivots,
and every valid selection is forced to use all of them. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.DenseCode

open ResiduePairs (Entry Ban)
open Peel (reads owners)
open ResidueLayout

set_option maxHeartbeats 3600000
set_option maxRecDepth 19000

private theorem filter_if_flatMap {α β : Type} (xs : List α) (p : α → Bool) (f : α → List β) :
    xs.flatMap (fun x => if p x then f x else []) = (xs.filter p).flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

private theorem filtered_single (xs : List Nat) (nd : xs.Nodup) {j : Nat} (used : j ∈ xs) :
    xs.filter (· == j) = [j] := by
  let found := xs.filter (· == j)
  have hj : j ∈ found := List.mem_filter.mpr ⟨used,by simp⟩
  have scope : found ⊆ [j] := by
    intro k hk
    exact List.mem_singleton.mpr (beq_iff_eq.mp (List.mem_filter.mp hk).2)
  have upper : found.length ≤ 1 := (nd.filter _).length_le_of_subset scope
  have lower := List.length_pos_of_mem hj
  obtain ⟨k,eq⟩ := List.length_eq_one_iff.mp (show found.length = 1 by omega)
  have kj : k = j := (List.mem_singleton.mp (scope (show k ∈ found by rw [eq]; simp)))
  exact eq.trans (by rw [kj])

theorem owners_bundle {q : ResidueReadouts.Input} {j : Nat} (fit : j < count q) :
    owners (dense q) j = bundle q j := by
  rw [owners,dense,List.filter_flatMap]
  change (List.range (count q)).flatMap (fun k => (bundle q k).filter (reads · j)) = _
  have split : (List.range (count q)).flatMap (fun k => (bundle q k).filter (reads · j)) =
      (List.range (count q)).flatMap (fun k => if k == j then bundle q k else []) := by
    apply List.flatMap_congr
    intro k _
    by_cases h : k = j
    · subst k
      simp [bundle,pivot_reads fit]
    · simp [bundle,h,other_pivot_unread fit (Ne.symm h)]
  rw [split,filter_if_flatMap,filtered_single _ List.nodup_range (List.mem_range.mpr fit)]
  simp

theorem axes_bundle {q : ResidueReadouts.Input} {j : Nat} (fit : j < count q) :
    axes (dense q) j = (atom q j (job q j).1,atom q j (job q j).2) := by
  simp [axes,owners_bundle fit,bundle]

theorem candidate_pivot {q : ResidueReadouts.Input} (good : Supported q) {j : Nat}
    (fit : j < count q) : candidate (dense q) j = true := by
  have scope := good.2 _ (job_mem fit)
  simp [candidate,owners_bundle fit,bundle,axes_bundle fit,tail_eq fit,word_nonempty scope.1,
    word_nonempty scope.2.1,word_disjoint scope.2.2]

private theorem atom_ne_of_lt {q : ResidueReadouts.Input} {a b : Nat} (ha : a < count q)
    (lt : a < b) (p : Entry) : atom q a p ≠ atom q b p := by
  intro eq
  have yes := pivot_reads ha p
  rw [eq,other_pivot_unread ha (Nat.ne_of_lt lt)] at yes
  contradiction

private theorem three_owners {q : ResidueReadouts.Input} {i j : Nat} (iSide : count q ≤ i)
    (fit : j < count q) {p : Entry} (endpoint : p = (job q j).1 ∨ p = (job q j).2)
    (seen : reads (atom q j p) i = true) :
    3 ≤ (owners (dense q) i).length := by
  obtain ⟨a,b,c,ha,hb,hc,ab,bc,ea,eb,ec⟩ := jobs_three q (job q j) (job_mem fit)
  rw [reads,atom_elsewhere q j i p (by omega)] at seen
  have supply (k : Nat) (hk : k < count q) (eq : job q k = job q j) :
      atom q k p ∈ owners (dense q) i := by
    apply List.mem_filter.mpr
    constructor
    · apply dense_member.mpr
      refine ⟨k,hk,?_⟩
      rw [eq]
      rcases endpoint with h | h
      · exact Or.inl (congrArg (atom q k) h)
      · exact Or.inr (congrArg (atom q k) h)
    · rwa [reads,atom_elsewhere q k i p (by omega)]
  have nd : [atom q a p,atom q b p,atom q c p].Nodup := by
    simp [List.nodup_cons,atom_ne_of_lt ha ab p,atom_ne_of_lt hb bc p,atom_ne_of_lt ha (ab.trans bc) p]
  apply nd.length_le_of_subset
  intro r used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact supply a ha ea
  · exact supply b hb eb
  · exact supply c hc ec

theorem pivots_mem_iff {q : ResidueReadouts.Input} (good : Supported q) (i : Nat) :
    i ∈ pivots (width q) (dense q) ↔ i < count q := by
  constructor
  · intro used
    by_contra! side
    have len : (owners (dense q) i).length = 2 := by rw [axes_members used]; rfl
    obtain ⟨inside,seen,_,_⟩ := axes_owned used
    obtain ⟨j,fit,eq | eq⟩ := dense_member.mp inside
    · rw [eq] at seen
      have h := three_owners side fit (Or.inl rfl) seen
      omega
    · rw [eq] at seen
      have h := three_owners side fit (Or.inr rfl) seen
      omega
  · intro fit
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (pivot_in_width fit),candidate_pivot good fit⟩

private theorem unique_row {q : ResidueReadouts.Input} (good : Supported q) {r : Row}
    (used : r ∈ dense q) :
    ∃ j ∈ pivots (width q) (dense q),reads r j = true ∧
      ∀ k ∈ pivots (width q) (dense q),reads r k = true → k = j := by
  obtain ⟨j,fit,rfl | rfl⟩ := dense_member.mp used
  all_goals
    refine ⟨j,(pivots_mem_iff good j).mpr fit,pivot_reads fit _,fun k hk seen => ?_⟩
    by_contra off
    rw [other_pivot_unread ((pivots_mem_iff good k).mp hk) off] at seen
    contradiction

theorem cover_found {q : ResidueReadouts.Input} (good : Supported q) :
    covered (dense q) (pivots (width q) (dense q)) = true := by
  apply List.all_eq_true.mpr
  intro r used
  obtain ⟨j,hj,seen,only⟩ := unique_row good used
  let picked := (pivots (width q) (dense q)).filter (reads r)
  have present : j ∈ picked := List.mem_filter.mpr ⟨hj,seen⟩
  have insideSingle : picked ⊆ [j] := by
    intro k hk
    obtain ⟨inPivots,read⟩ := List.mem_filter.mp hk
    exact List.mem_singleton.mpr (only k inPivots read)
  have nd : picked.Nodup := (List.nodup_range.filter _).filter _
  have upper : picked.length ≤ 1 := nd.length_le_of_subset insideSingle
  have lower := List.length_pos_of_mem present
  exact beq_iff_eq.mpr (show picked.length = 1 by omega)

theorem disjoint_found {q : ResidueReadouts.Input} (good : Supported q) :
    disjoint (blockList (dense q) (pivots (width q) (dense q))) = true := by
  have isWord {u : Word} (h : u ∈ blockList (dense q) (pivots (width q) (dense q))) :
      ∃ v,u = word q v := by
    obtain ⟨j,used,eq⟩ := blockList_exact.mp h
    have fit := (pivots_mem_iff good j).mp used
    rw [axes_bundle fit,tail_eq fit,tail_eq fit] at eq
    exact eq.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  apply List.all_eq_true.mpr
  intro u hu
  apply List.all_eq_true.mpr
  intro v hv
  obtain ⟨a,rfl⟩ := isWord hu
  obtain ⟨b,rfl⟩ := isWord hv
  by_cases eq : a = b
  · simp [eq]
  · simp [word_disjoint eq]

theorem scan_found {q : ResidueReadouts.Input} (good : Supported q) :
    (scan (width q) (dense q)).isSome = true := by
  simp [scan,cover_found good,disjoint_found good]

theorem selection_found {q : ResidueReadouts.Input} (good : Supported q) :
    (Selection.select (width q) (dense q)).isSome = true := by
  apply (Selection.select_available _ _).mpr
  exact ⟨_,fun _ h => h,cover_found good,disjoint_found good⟩

theorem selection_forced {q : ResidueReadouts.Input} (good : Supported q) {js : List Nat}
    (valid : Selection.Valid (width q) (dense q) js) (j : Nat) :
    j ∈ js ↔ j ∈ pivots (width q) (dense q) := by
  refine ⟨fun h => valid.1 h,fun h => ?_⟩
  have fit := (pivots_mem_iff good j).mp h
  have used : atom q j (job q j).1 ∈ dense q := dense_member.mpr ⟨j,fit,Or.inl rfl⟩
  obtain ⟨k,hk,seen,_⟩ := covered_exact valid.2.1 used
  obtain ⟨a,_,_,only⟩ := unique_row good used
  have same := (only k (valid.1 hk) seen).trans (only j h (pivot_reads fit _)).symm
  rwa [same] at hk

theorem atom_reads_iff {q : ResidueReadouts.Input} {j : Nat} (fit : j < count q)
    (p : Entry) (scope : p.1 < q.1.length) (i : Nat) :
    reads (atom q j p) i = true ↔ i = j ∨ i = left q p.1 ∨ i = right q p.1 := by
  by_cases eq : i = j
  · subst i
    simp [pivot_reads fit]
  · rw [reads,atom_elsewhere q j i p eq]
    by_cases inside : i < width q
    · have nonzero : ((word q p.1).getD i 0 != 0) = true ↔
          (word q p.1).getD i 0 ≠ 0 := by simp
      rw [nonzero,ne_eq,word_zero_iff q p.1 i inside]
      tauto
    · rw [word_outside q p.1 i (by omega)]
      have pivot := pivot_in_width fit
      have l := bound_left scope
      have r := bound_right scope
      have nl : i ≠ left q p.1 := by omega
      have nr : i ≠ right q p.1 := by omega
      simp [eq,nl,nr]

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.DenseCode
