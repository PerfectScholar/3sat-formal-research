import ResidualNAEQuadraticCliqueSymmetricPairCountExtrema

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.Pinned

open TernaryProfile (Spin)

set_option maxHeartbeats 950000

def field (es : List Coupling) (p q : Key) : Int := 2*bias es p q

def order (es : List Coupling) (p : Key) (xs : List Key) : List Key :=
  xs.insertionSort (fun u v => field es p u ≤ field es p v)

theorem order_perm (es : List Coupling) (p : Key) (xs : List Key) : (order es p xs).Perm xs :=
  List.perm_insertionSort ..

theorem order_sorted (es : List Coupling) (p : Key) (xs : List Key) :
    (order es p xs).Pairwise (fun u v => field es p u ≤ field es p v) := by
  let rel (u v : Key) := field es p u ≤ field es p v
  let total : Std.Total rel := ⟨fun a b => Int.le_total (field es p a) (field es p b)⟩
  let trans : IsTrans Key rel := ⟨fun _ _ _ a b => Int.le_trans a b⟩
  exact List.pairwise_insertionSort rel xs

def sumOf {α : Type} (w : α → Int) (xs : List α) : Int := (xs.map w).sum

@[simp] private theorem sum_cons {α : Type} (w : α → Int) (x : α) (xs : List α) :
    sumOf w (x::xs) = w x + sumOf w xs := rfl

private theorem prefix_min {α : Type} (w : α → Int) {xs ys : List α}
    (sub : xs.Sublist ys) (sorted : ys.Pairwise (fun u v => w u ≤ w v)) :
    sumOf w (ys.take xs.length) ≤ sumOf w xs := by
  induction sub with
  | slnil => rfl
  | @cons xs ys x sub ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    cases hlen : xs.length with
    | zero => simp [List.length_eq_zero_iff.mp hlen,sumOf]
    | succ n =>
      have inside : n < ys.length := by have len := sub.length_le; omega
      have prev := ih tail
      rw [hlen,List.take_succ_eq_append_getElem inside] at prev
      have le := first ys[n] (List.getElem_mem ..)
      rw [List.take_succ_cons,sum_cons]
      simp only [sumOf,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero] at prev
      exact (Int.add_le_add_right le _).trans (by simpa only [sumOf,add_comm] using prev)
  | @cons_cons xs ys x sub ih =>
    simp only [List.length_cons,List.take_succ_cons,sum_cons]
    exact Int.add_le_add_left (ih (List.pairwise_cons.mp sorted).2) _

private theorem prefix_neg {α : Type} (w : α → Int) (xs : List α) :
    sumOf (fun x => -w x) xs = -sumOf w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih,add_comm]

private theorem suffix_max {α : Type} (w : α → Int) {xs ys : List α}
    (sub : xs.Sublist ys) (sorted : ys.Pairwise (fun u v => w u ≤ w v)) :
    sumOf w xs ≤ sumOf w (ys.drop (ys.length-xs.length)) := by
  have ord : ys.reverse.Pairwise (fun u v => -w u ≤ -w v) := by
    apply sorted.reverse.imp
    intro u v h
    omega
  have h := prefix_min (fun x => -w x) sub.reverse ord
  rw [List.length_reverse,List.take_reverse,prefix_neg,prefix_neg] at h
  simp only [sumOf,List.map_reverse,List.sum_reverse] at h ⊢
  omega

def fieldSum {α : Type} (w : α → Int) (z : α → Spin) (xs : List α) : Int :=
  sumOf (fun x => w x*TernaryProfile.signed (z x)) xs

theorem field_sum_split {α : Type} (w : α → Int) (z : α → Spin) (xs : List α) :
    fieldSum w z xs =
      sumOf w (xs.filter fun x => z x == 1) - sumOf w (xs.filter fun x => z x == 2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold fieldSum at ih ⊢
    rw [sum_cons,ih,List.filter_cons,List.filter_cons]
    generalize z x = a
    fin_cases a <;> norm_num [TernaryProfile.signed] <;> omega

theorem count_filter {α : Type} (xs : List α) (z : α → Spin) :
    counts (xs.map z) = ((xs.filter (fun x => z x == 1)).length,
      (xs.filter (fun x => z x == 2)).length) := by
  simp only [counts,List.countP_eq_length_filter,List.filter_map,List.length_map,Function.comp_def]

def extremes {α : Type} (w : α → Int) (xs : List α) (c : Counts) : Int :=
  sumOf w (xs.take c.1) - sumOf w (xs.drop (xs.length-c.2))

theorem extremes_lower {α : Type} (w : α → Int) (z : α → Spin) {xs : List α}
    (sorted : xs.Pairwise (fun u v => w u ≤ w v)) :
    extremes w xs (counts (xs.map z)) ≤ fieldSum w z xs := by
  have hl := prefix_min w (List.filter_sublist (p := fun x => z x == 1) (l := xs)) sorted
  have hr := suffix_max w (List.filter_sublist (p := fun x => z x == 2) (l := xs)) sorted
  rw [extremes,count_filter,field_sum_split]
  dsimp only
  omega

def plan {α : Type} (xs : List α) (c : Counts) : List (α × Spin) :=
  (xs.take c.1).map (fun x => (x,1)) ++
    ((xs.drop c.1).take (xs.length-c.1-c.2)).map (fun x => (x,0)) ++
      (xs.drop (xs.length-c.2)).map (fun x => (x,2))

theorem plan_keys {α : Type} {xs : List α} {c : Counts} (h : c.1+c.2 ≤ xs.length) :
    (plan xs c).map Prod.fst = xs := by
  have offset : c.1+(xs.length-c.1-c.2) = xs.length-c.2 := by omega
  simp only [plan,List.map_append,List.map_map,Function.comp_def,List.map_id']
  rw [List.append_assoc,← offset,← List.drop_drop,List.take_append_drop,List.take_append_drop]

theorem plan_counts {α : Type} {xs : List α} {c : Counts} (h : c.1+c.2 ≤ xs.length) :
    counts ((plan xs c).map Prod.snd) = c := by
  have left : c.1 ≤ xs.length := by omega
  have right : c.2 ≤ xs.length := by omega
  have ll : min c.1 xs.length = c.1 := Nat.min_eq_left left
  have rr : xs.length-(xs.length-c.2) = c.2 := by omega
  obtain ⟨i,j⟩ := c
  simp [plan,counts,List.map_map,List.countP_replicate,ll,rr,Function.comp_def]

theorem plan_field {α : Type} (w : α → Int) (xs : List α) (c : Counts) :
    sumOf (fun v : α × Spin => w v.1*TernaryProfile.signed v.2) (plan xs c) = extremes w xs c := by
  have zero : TernaryProfile.signed (0 : Spin) = 0 := by decide
  have pos : TernaryProfile.signed (1 : Spin) = 1 := by decide
  have neg : TernaryProfile.signed (2 : Spin) = -1 := by decide
  simp only [sumOf,plan,extremes,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    zero,pos,neg,mul_one,mul_zero,mul_neg]
  change sumOf w _ + sumOf (fun _ => 0) _ + sumOf (fun x => -w x) _ = sumOf w _ - sumOf w _
  have zeros (ls : List α) : sumOf (fun _ => 0) ls = 0 := by
    induction ls <;> simp [* ,sumOf]
  rw [zeros,prefix_neg]
  omega

#print axioms order_sorted
#print axioms extremes_lower
#print axioms plan_keys
#print axioms plan_counts
#print axioms plan_field

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.Pinned
