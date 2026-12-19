import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairDominantCutContractionNative
import ResidualUniqueAutarky

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

namespace RowAggregation

open scoped BigOperators

set_option maxHeartbeats 2400000

def evalRows {α : Type} (rows : List (α × Nat)) (f : α → Bool) : Nat :=
  (rows.map fun r => if f r.1 then r.2 else 0).sum

def weightAt {α : Type} [DecidableEq α] (rows : List (α × Nat)) (k : α) : Nat :=
  ((rows.filter fun r => r.1 == k).map Prod.snd).sum

def mergeRows {α : Type} [DecidableEq α] (rows : List (α × Nat)) : List (α × Nat) :=
  (((rows.map Prod.fst).dedup).map fun k => (k,weightAt rows k)).filter fun r => r.2 != 0

private theorem weight_cons {α : Type} [DecidableEq α] (r : α × Nat) (rows : List (α × Nat)) (k : α) :
    weightAt (r::rows) k = (if k = r.1 then r.2 else 0)+weightAt rows k := by
  by_cases h : k = r.1
  · simp [weightAt,h]
  · simp [weightAt,h,Ne.symm h]

private theorem grouped_sum {α : Type} [DecidableEq α] (rows : List (α × Nat)) (keys : Finset α)
    (f : α → Bool) (covers : ∀ r ∈ rows, r.1 ∈ keys) :
    (∑ k ∈ keys, if f k then weightAt rows k else 0) = evalRows rows f := by
  induction rows with
  | nil => simp [weightAt,evalRows]
  | cons r rows ih =>
    have step (k : α) :
        (if f k then weightAt (r::rows) k else 0) =
          (if k = r.1 then (if f r.1 then r.2 else 0) else 0)+(if f k then weightAt rows k else 0) := by
      rw [weight_cons]
      by_cases key : k = r.1
      · subst k
        cases f r.1 <;> simp
      · simp [key]
    simp only [step,Finset.sum_add_distrib,evalRows,List.map_cons,List.sum_cons]
    have tail := ih (fun t ht => covers t (List.mem_cons_of_mem _ ht))
    change (∑ k ∈ keys, if k = r.1 then (if f r.1 then r.2 else 0) else 0)+
      (∑ k ∈ keys, if f k then weightAt rows k else 0) =
      (if f r.1 then r.2 else 0)+evalRows rows f
    rw [tail]
    congr 1
    rw [Finset.sum_eq_single_of_mem r.1 (covers r List.mem_cons_self)]
    · simp
    · intro k _ ne
      simp [ne]

private theorem keep_nonzero {α : Type} (rows : List (α × Nat)) (f : α → Bool) :
    evalRows (rows.filter fun r => r.2 != 0) f = evalRows rows f := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    by_cases zero : r.2 = 0
    · simp [evalRows,zero] at ih ⊢
      exact ih
    · simp only [List.filter_cons,bne_iff_ne.mpr zero,ite_true]
      change (if f r.1 then r.2 else 0)+evalRows (rs.filter fun r => r.2 != 0) f =
        (if f r.1 then r.2 else 0)+evalRows rs f
      rw [ih]

theorem merge_rows_exact {α : Type} [DecidableEq α] (rows : List (α × Nat)) (f : α → Bool) :
    evalRows (mergeRows rows) f = evalRows rows f := by
  rw [mergeRows,keep_nonzero]
  let keys := (rows.map Prod.fst).dedup
  unfold evalRows
  rw [List.map_map]
  change (keys.map fun k => if f k then weightAt rows k else 0).sum = _
  rw [← List.sum_toFinset _ (List.nodup_dedup _)]
  exact grouped_sum rows keys.toFinset f (fun r hr => List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_map_of_mem hr)))

theorem merge_rows_key {α : Type} [DecidableEq α] {rows : List (α × Nat)} {r : α × Nat} (hit : r ∈ mergeRows rows) :
    ∃ old ∈ rows, old.1 = r.1 := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hit)
  exact List.mem_map.mp (List.mem_dedup.mp hk)

theorem merge_rows_unique {α : Type} [DecidableEq α] (rows : List (α × Nat)) : ((mergeRows rows).map Prod.fst).Nodup := by
  have unique : ((((rows.map Prod.fst).dedup).map fun k => (k,weightAt rows k)).map Prod.fst).Nodup := by
    simpa only [List.map_map,show (Prod.fst ∘ fun k => (k,weightAt rows k)) = id from rfl,List.map_id]
      using (List.nodup_dedup (rows.map Prod.fst))
  exact unique.sublist (List.Sublist.map _ List.filter_sublist)

theorem merge_rows_size {α : Type} [DecidableEq α] (rows : List (α × Nat)) : (mergeRows rows).length ≤ rows.length := by
  unfold mergeRows
  apply (List.length_filter_le ..).trans
  simpa only [List.length_map] using (List.dedup_sublist (rows.map Prod.fst)).length_le

def oriented (w : Key × Nat) : Key × Nat := if w.1.1 ≤ w.1.2 then w else (w.1.swap,w.2)

def simpleWires (ws : Wires) : Wires := mergeRows ((ws.map oriented).filter fun w => w.1.1 != w.1.2)

def compact (q : Network) : Network := (mergeRows q.1,simpleWires q.2)

theorem orient_capacity (ws : Wires) (s : Nat → Bool) : capacity (ws.map oriented) s = capacity ws s := by
  unfold capacity
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro w _
  by_cases order : w.1.1 ≤ w.1.2
  · simp [oriented,order]
  · by_cases same : s w.1.1 = s w.1.2
    · simp [oriented,order,same]
    · simp [oriented,order,same,Ne.symm same]

private theorem no_loop_capacity (ws : Wires) (s : Nat → Bool) :
    capacity (ws.filter fun w => w.1.1 != w.1.2) s = capacity ws s := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases h : w.1.1 = w.1.2
    · simp [capacity,h] at ih ⊢
      exact ih
    · simp only [List.filter_cons,bne_iff_ne.mpr h,ite_true]
      change (if s w.1.1 != s w.1.2 then w.2 else 0)+capacity (ws.filter fun w => w.1.1 != w.1.2) s =
        (if s w.1.1 != s w.1.2 then w.2 else 0)+capacity ws s
      rw [ih]

theorem compact_exact (q : Network) (s : Nat → Bool) :
    mass (compact q).1 s = mass q.1 s ∧ capacity (compact q).2 s = capacity q.2 s := by
  constructor
  · exact merge_rows_exact q.1 s
  · change evalRows (mergeRows ((q.2.map oriented).filter fun w => w.1.1 != w.1.2))
      (fun k => s k.1 != s k.2) = capacity q.2 s
    rw [merge_rows_exact]
    change capacity ((q.2.map oriented).filter fun w => w.1.1 != w.1.2) s = _
    rw [no_loop_capacity,orient_capacity]

def totalWeight (q : Network) : Nat := (q.1.map Prod.snd).sum+(q.2.map Prod.snd).sum

theorem compact_weight (q : Network) : totalWeight (compact q) ≤ totalWeight q := by
  have d := merge_rows_exact q.1 (fun _ => true)
  have w := merge_rows_exact ((q.2.map oriented).filter fun w => w.1.1 != w.1.2) (fun _ => true)
  simp only [evalRows,ite_true] at d w
  have small : ((((q.2.map oriented).filter fun w => w.1.1 != w.1.2).map Prod.snd).sum)
      ≤ ((q.2.map oriented).map Prod.snd).sum :=
    List.Sublist.sum_le_sum ((List.filter_sublist ..).map _) (fun _ _ => Nat.zero_le _)
  have eq : ((q.2.map oriented).map Prod.snd).sum = (q.2.map Prod.snd).sum := by
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    change (oriented x).2 = x.2
    unfold oriented
    split <;> rfl
  unfold totalWeight compact simpleWires
  rw [d,w]
  exact Nat.add_le_add_left (small.trans_eq eq) _

theorem compact_size (q : Network) : (compact q).1.length ≤ q.1.length ∧ (compact q).2.length ≤ q.2.length := by
  refine ⟨merge_rows_size _,(merge_rows_size _).trans ?_⟩
  exact (List.length_filter_le ..).trans_eq (List.length_map ..)

theorem compact_keys (q : Network) : ((compact q).1.map Prod.fst).Nodup ∧ ((compact q).2.map Prod.fst).Nodup :=
  ⟨merge_rows_unique _,merge_rows_unique _⟩

theorem compact_names (q : Network) : names (compact q) ⊆ names q := by
  intro v hv
  rcases List.mem_append.mp hv with left | right
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp left
    obtain ⟨old,ho,eq⟩ := merge_rows_key hd
    exact List.mem_append_left _ (List.mem_map.mpr ⟨old,ho,eq⟩)
  · obtain ⟨w,hw,seen⟩ := List.mem_flatMap.mp right
    obtain ⟨old,ho,eq⟩ := merge_rows_key hw
    obtain ⟨src,hsrc,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter ho)
    have endpoints : v ∈ [src.1.1,src.1.2] := by
      rw [← eq] at seen
      unfold oriented at seen
      split at seen
      · exact seen
      · simpa [or_comm] using seen
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨src,hsrc,endpoints⟩)

theorem compact_no_loops (q : Network) : ∀ w ∈ (compact q).2, w.1.1 < w.1.2 := by
  intro w hit
  obtain ⟨a,ha,eq⟩ := merge_rows_key hit
  obtain ⟨src,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter ha)
  have away := bne_iff_ne.mp (List.mem_filter.mp ha).2
  by_cases h : src.1.1 ≤ src.1.2
  · simp only [oriented,h,ite_true] at eq away
    rw [← eq]
    omega
  · simp only [oriented,h,ite_false] at eq away
    rw [← eq]
    simp only [Prod.swap] at *
    omega

#print axioms merge_rows_exact
#print axioms compact_exact
#print axioms compact_weight
#print axioms compact_keys
#print axioms compact_names
#print axioms compact_no_loops

end RowAggregation
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
