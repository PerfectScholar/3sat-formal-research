import ResidualGuardedParityStreams

/-! Bottleneck feasibility for two fixed orders is a two-dimensional monotone-path problem. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.ScheduleGrid

abbrev Mask := Nat → Nat → Bool

inductive Path (allowed : Mask) : Nat → Nat → Prop where
  | start (ok : allowed 0 0 = true) : Path allowed 0 0
  | left {i j : Nat} (prior : Path allowed i j) (ok : allowed (i+1) j = true) : Path allowed (i+1) j
  | right {i j : Nat} (prior : Path allowed i j) (ok : allowed i (j+1) = true) : Path allowed i (j+1)

def fill : List Bool → List Bool → Bool → List Bool
  | [],_,_ => []
  | openCell::rest,up,left =>
      let good := openCell && (left || up.headD false)
      good :: fill rest (up.drop 1) good

theorem fill_count (mask up : List Bool) (left : Bool) : (fill mask up left).length = mask.length := by
  induction mask generalizing up left with
  | nil => rfl
  | cons b rest ih => simp [fill,ih]

private theorem getD_drop (xs : List Bool) (j : Nat) :
    (xs.drop 1).getD j false = xs.getD (j+1) false := by cases xs <;> simp

theorem fill_cell (mask up : List Bool) (left : Bool) (j : Nat) (inside : j < mask.length) :
    (fill mask up left).getD j false = (mask.getD j false &&
      ((if j = 0 then left else (fill mask up left).getD (j-1) false) || up.getD j false)) := by
  induction mask generalizing up left j with
  | nil => simp at inside
  | cons h rest ih =>
    cases j with
    | zero => cases up <;> rfl
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ inside
      let good := h && (left || up.headD false)
      simp only [fill,List.getD_cons_succ,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      rw [ih (up.drop 1) good j hj,getD_drop]
      cases j <;> simp [good]

def rowMask (allowed : Mask) (m i : Nat) : List Bool :=
  (List.range (m+1)).map (allowed i)

def row (allowed : Mask) (m : Nat) : Nat → List Bool
  | 0 => fill (rowMask allowed m 0) [] true
  | i+1 => fill (rowMask allowed m (i+1)) (row allowed m i) false

def atCell (allowed : Mask) (m i j : Nat) : Bool := (row allowed m i).getD j false

theorem row_count (allowed : Mask) (m i : Nat) : (row allowed m i).length = m+1 := by
  cases i <;> simp [row,fill_count,rowMask]

private theorem mask_get (allowed : Mask) (m i j : Nat) (inside : j ≤ m) :
    (rowMask allowed m i).getD j false = allowed i j := by
  have jlt : j < (rowMask allowed m i).length := by simp [rowMask]; omega
  rw [List.getD_eq_getElem _ _ jlt]
  simp [rowMask]

private theorem cell_zero_zero (allowed : Mask) (m : Nat) :
    atCell allowed m 0 0 = allowed 0 0 := by
  unfold atCell
  rw [row,fill_cell _ _ _ _ (by simp [rowMask]),mask_get _ _ _ _ (by omega)]
  simp

private theorem cell_zero_succ (allowed : Mask) (m j : Nat) (inside : j+1 ≤ m) :
    atCell allowed m 0 (j+1) = (allowed 0 (j+1) && atCell allowed m 0 j) := by
  unfold atCell
  rw [row,fill_cell _ _ _ _ (by simp [rowMask]; omega),mask_get _ _ _ _ inside]
  simp

private theorem cell_succ_zero (allowed : Mask) (m i : Nat) :
    atCell allowed m (i+1) 0 = (allowed (i+1) 0 && atCell allowed m i 0) := by
  unfold atCell
  rw [row,fill_cell _ _ _ _ (by simp [rowMask]),mask_get _ _ _ _ (by omega)]
  simp

private theorem cell_succ_succ (allowed : Mask) (m i j : Nat) (inside : j+1 ≤ m) :
    atCell allowed m (i+1) (j+1) =
      (allowed (i+1) (j+1) && (atCell allowed m (i+1) j || atCell allowed m i (j+1))) := by
  unfold atCell
  rw [row,fill_cell _ _ _ _ (by simp [rowMask]; omega),mask_get _ _ _ _ inside]
  simp

theorem cell_exact (allowed : Mask) (m i j : Nat) (inside : j ≤ m) :
    atCell allowed m i j = true ↔ Path allowed i j := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero =>
      rw [cell_zero_zero]
      exact ⟨Path.start,fun h => by cases h; assumption⟩
    | succ j ih =>
      rw [cell_zero_succ _ _ _ inside,Bool.and_eq_true,ih (by omega)]
      exact ⟨fun ⟨ok,prev⟩ => Path.right prev ok,fun h => by cases h; exact ⟨‹_ = true›,‹Path ..›⟩⟩
  | succ i above =>
    induction j with
    | zero =>
      rw [cell_succ_zero,Bool.and_eq_true,above 0 (by omega)]
      exact ⟨fun ⟨ok,prev⟩ => Path.left prev ok,fun h => by cases h; exact ⟨‹_ = true›,‹Path ..›⟩⟩
    | succ j before =>
      rw [cell_succ_succ _ _ _ _ inside,Bool.and_eq_true,Bool.or_eq_true,before (by omega),above (j+1) inside]
      constructor
      · rintro ⟨ok,prev | prev⟩
        · exact Path.right prev ok
        · exact Path.left prev ok
      · intro h
        cases h with
        | left prev ok => exact ⟨ok,Or.inr prev⟩
        | right prev ok => exact ⟨ok,Or.inl prev⟩

def gap (l r : List Nat) (i j : Nat) : Nat :=
  ((l.take i).filter fun v => (r.drop j).contains v).length +
    ((r.take j).filter fun v => (l.drop i).contains v).length

theorem gap_cap (l r : List Nat) (i j : Nat) : gap l r i j ≤ l.length + r.length := by
  apply Nat.add_le_add
  · exact (List.length_filter_le _ _).trans (by simp)
  · exact (List.length_filter_le _ _).trans (by simp)

def threshold (l r : List Nat) (k : Nat) : Bool :=
  atCell (fun i j => decide (gap l r i j ≤ k)) r.length l.length r.length

theorem threshold_exact (l r : List Nat) (k : Nat) :
    threshold l r k = true ↔ Path (fun i j => decide (gap l r i j ≤ k)) l.length r.length :=
  cell_exact _ _ _ _ (Nat.le_refl _)

private theorem cap_path (l r : List Nat) (i j : Nat) :
    Path (fun i j => decide (gap l r i j ≤ l.length+r.length)) i j := by
  induction i with
  | zero =>
    induction j with
    | zero => exact .start (decide_eq_true (gap_cap ..))
    | succ j ih => exact .right ih (decide_eq_true (gap_cap ..))
  | succ i ih => exact .left ih (decide_eq_true (gap_cap ..))

def optimum (l r : List Nat) : Option Nat :=
  (List.range (l.length+r.length+1)).find? (threshold l r)

theorem optimum_total (l r : List Nat) : (optimum l r).isSome = true := by
  cases eq : optimum l r with
  | some => rfl
  | none =>
    have yes := (threshold_exact l r _).mpr (cap_path l r l.length r.length)
    exact False.elim ((List.find?_eq_none.mp eq _ (List.mem_range.mpr (by omega))) yes)

theorem optimum_exact {l r : List Nat} {k : Nat} (hit : optimum l r = some k) :
    Path (fun i j => decide (gap l r i j ≤ k)) l.length r.length ∧
      ∀ z < k, ¬Path (fun i j => decide (gap l r i j ≤ z)) l.length r.length := by
  have good := List.find?_some (p := threshold l r) hit
  refine ⟨(threshold_exact l r k).mp good,?_⟩
  intro z less witness
  obtain ⟨_,i,hi,key,first⟩ := List.find?_eq_some_iff_getElem.mp hit
  have eq : i = k := by simpa using key
  have earlier := first z (by omega : z < i)
  have yes := (threshold_exact l r _).mpr witness
  simp [yes] at earlier

theorem path_rank {allowed : Mask} {i j : Nat} (path : Path allowed i j) (n : Nat) (fits : n ≤ i+j) :
    ∃ x y, x+y = n ∧ allowed x y = true := by
  induction path with
  | start ok =>
    have zero : n = 0 := by omega
    exact ⟨0,0,zero.symm,ok⟩
  | @left i j prev ok ih =>
    by_cases terminal : n = i+1+j
    · exact ⟨i+1,j,terminal.symm,ok⟩
    · exact ih (by omega)
  | @right i j prev ok ih =>
    by_cases terminal : n = i+(j+1)
    · exact ⟨i,j+1,terminal.symm,ok⟩
    · exact ih (by omega)

theorem reverse_middle (xs : List Nat) (i j : Nat) (middle : i+j = xs.length) :
    gap xs xs.reverse i j = xs.length := by
  have one : xs.reverse.drop j = (xs.take i).reverse := by
    rw [List.drop_reverse,show xs.length-j=i by omega]
  have two : xs.reverse.take j = (xs.drop i).reverse := by
    rw [List.take_reverse,show xs.length-j=i by omega]
  have keep (ys : List Nat) : (ys.filter fun v => ys.reverse.contains v) = ys :=
    List.filter_eq_self.mpr (fun v hv => List.contains_iff_mem.mpr (List.mem_reverse.mpr hv))
  have keepRev (ys : List Nat) : (ys.reverse.filter fun v => ys.contains v) = ys.reverse :=
    List.filter_eq_self.mpr (fun v hv => List.contains_iff_mem.mpr (List.mem_reverse.mp hv))
  rw [gap,one,two,keep,keepRev,List.length_reverse,← List.length_append,List.take_append_drop]

theorem reversed_optimum (xs : List Nat) : optimum xs xs.reverse = some xs.length := by
  have adequate : Path (fun i j => decide (gap xs xs.reverse i j ≤ xs.length)) xs.length xs.reverse.length := by
    have first (i : Nat) : Path (fun i j => decide (gap xs xs.reverse i j ≤ xs.length)) i 0 := by
      have fit (i : Nat) : gap xs xs.reverse i 0 ≤ xs.length := by
        simp only [gap,List.take_zero,List.filter_nil,List.length_nil,Nat.add_zero]
        exact (List.length_filter_le _ _).trans (by simp)
      induction i with
      | zero => exact Path.start (decide_eq_true (fit 0))
      | succ i ih => exact Path.left ih (decide_eq_true (fit (i+1)))
    have rows (j : Nat) : Path (fun i j => decide (gap xs xs.reverse i j ≤ xs.length)) xs.length j := by
      induction j with
      | zero => exact first xs.length
      | succ j ih =>
        apply Path.right ih
        apply decide_eq_true
        simp only [gap,List.drop_length,List.contains_nil,List.filter_false,List.length_nil,Nat.add_zero]
        exact (List.length_filter_le _ _).trans (by simp)
    exact rows _
  have existsK := optimum_total xs xs.reverse
  cases found : optimum xs xs.reverse with
  | none => simp [found] at existsK
  | some k =>
    obtain ⟨path,minimal⟩ := optimum_exact found
    obtain ⟨i,j,diagonal,yes⟩ := path_rank path xs.length (by simp)
    have low : xs.length ≤ k := by
      have yes' := of_decide_eq_true yes
      rwa [reverse_middle xs i j diagonal] at yes'
    have high : k ≤ xs.length := by
      by_contra! large
      exact minimal _ large adequate
    rw [Nat.le_antisymm high low]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.ScheduleGrid

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.ScheduleGrid.cell_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.ScheduleGrid.optimum_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.ScheduleGrid.reversed_optimum
