import ResidualGuardedParityDelayedFactoredSolver

/-! Bound the work stored inside each product independently of the number of products. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored

open AffineRows (Equations)

def rowHeight (f : Factor) : Nat := (f.2.map List.length).foldr max 0

def rowBudget (fs : Body) : Nat := (fs.map rowHeight).sum

theorem rowHeight_le (f : Factor) (n : Nat) :
    rowHeight f ≤ n ↔ ∀ F ∈ f.2, F.length ≤ n := by
  rcases f with ⟨ns,options⟩
  induction options with
  | nil => simp [rowHeight]
  | cons F rest ih =>
    simpa only [rowHeight,List.map_cons,List.foldr_cons,max_le_iff,List.forall_mem_cons] using
      and_congr_right (fun (_ : F.length ≤ n) => ih)

theorem rowBudget_cons (f : Factor) (fs : Body) :
    rowBudget (f::fs) = rowHeight f + rowBudget fs := rfl

theorem expand_rows (fs : Body) (F : Equations) (inExpand : F ∈ expand fs) : F.length ≤ rowBudget fs := by
  induction fs generalizing F with
  | nil =>
    have empty : expand [] = [[]] := rfl
    obtain rfl := List.mem_singleton.mp (empty ▸ inExpand)
    decide
  | cons f fs ih =>
    obtain ⟨G,hG,H,hH,rfl⟩ := mem_expand_cons.mp inExpand
    rw [List.length_append,rowBudget_cons]
    exact Nat.add_le_add ((rowHeight_le _ _).mp le_rfl G hG) (ih H hH)

structure Layout (cap n : Nat) (fs : Body) : Prop where
  factors : fs.length ≤ n
  rows : rowBudget fs ≤ n
  alternatives : ∀ f ∈ fs, f.2.length ≤ max 1 cap

theorem Layout.weaken {cap m n : Nat} {fs : Body} (layout : Layout cap m fs) (leq : m ≤ n) :
    Layout cap n fs := ⟨layout.factors.trans leq,layout.rows.trans leq,layout.alternatives⟩

theorem layout_nil (cap n : Nat) : Layout cap n [] :=
  ⟨Nat.zero_le _,Nat.zero_le _,by simp⟩

private theorem pin_stats (v : Nat) (b : Bool) (fs : Body) (A : Nat)
    (alt : ∀ f ∈ fs, f.2.length ≤ A) (one : 1 ≤ A) :
    (pinBody v b fs).length ≤ fs.length+1 ∧
      rowBudget (pinBody v b fs) ≤ rowBudget fs+1 ∧
      ∀ f ∈ pinBody v b fs, f.2.length ≤ A := by
  induction fs with
  | nil => exact ⟨le_rfl,le_rfl,by simpa [pinBody,singleton] using one⟩
  | cons f fs ih =>
    have atF := alt f List.mem_cons_self
    have atRest := ih (fun g hg => alt g (List.mem_cons_of_mem _ hg))
    by_cases seen : f.1.contains v
    · rw [pinBody,ite_eq_left seen]
      have height : rowHeight (pinned f v b) ≤ rowHeight f+1 := by
        apply (rowHeight_le _ _).mpr
        intro F hF
        obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hF
        exact Nat.succ_le_succ ((rowHeight_le _ _).mp le_rfl G hG)
      refine ⟨Nat.le_succ _,?_,?_⟩
      · simp only [rowBudget_cons]
        omega
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | rest
        · simpa only [pinned,List.length_map] using atF
        · exact alt g (List.mem_cons_of_mem _ rest)
    · rw [pinBody,ite_eq_right seen]
      refine ⟨Nat.succ_le_succ atRest.1,?_,?_⟩
      · simp only [rowBudget_cons]
        have := atRest.2.1
        omega
      · intro g hg
        exact (List.mem_cons.mp hg).elim (fun eq => eq ▸ atF) (atRest.2.2 g)

theorem pin_layout {cap n : Nat} (v : Nat) (b : Bool) (fs : Body) (layout : Layout cap n fs) :
    Layout cap (n+1) (pinBody v b fs) := by
  obtain ⟨length,rows,alternatives⟩ := pin_stats v b fs _ layout.alternatives (le_max_left ..)
  exact ⟨length.trans (Nat.succ_le_succ layout.factors),rows.trans (Nat.succ_le_succ layout.rows),alternatives⟩

theorem projectFactor_limits (hidden : List Nat) (f : Factor) :
    (projectFactor hidden f).2.length = f.2.length ∧
      rowHeight (projectFactor hidden f) ≤ rowHeight f := by
  by_cases needed : f.1.any (hidden.contains ·)
  · rw [projectFactor,ite_eq_left needed]
    refine ⟨List.length_map _, (rowHeight_le _ _).mpr ?_⟩
    intro H hH
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hH
    exact (AffineRows.project_length F hidden).trans ((rowHeight_le _ _).mp le_rfl F hF)
  · rw [projectFactor,ite_eq_right needed]
    exact ⟨rfl,le_rfl⟩

private theorem project_rows (hidden : List Nat) (fs : Body) :
    rowBudget (projectBody hidden fs) ≤ rowBudget fs := by
  induction fs with
  | nil => exact le_rfl
  | cons f fs ih => exact Nat.add_le_add (projectFactor_limits hidden f).2 ih

theorem project_layout {cap n : Nat} (hidden : List Nat) (fs : Body) (layout : Layout cap n fs) :
    Layout cap n (projectBody hidden fs) := by
  refine ⟨by simpa only [projectBody,List.length_map] using layout.factors,
    (project_rows hidden fs).trans layout.rows,?_⟩
  intro g hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  rw [(projectFactor_limits hidden f).1]
  exact layout.alternatives f hf

private theorem suffixUnion_rows (xs ys : Body) :
    rowHeight (suffixUnion xs ys) ≤ max (rowBudget xs) (rowBudget ys) := by
  apply (rowHeight_le _ _).mpr
  intro F hF
  exact (List.mem_append.mp hF).elim
    (fun hx => (expand_rows _ _ hx).trans (le_max_left ..))
    (fun hy => (expand_rows _ _ hy).trans (le_max_right ..))

theorem merge_limits {cap : Nat} {xs ys out : Body} (merged : merge cap xs ys = some out) :
    out.length ≤ max xs.length ys.length ∧
    rowBudget out ≤ max (rowBudget xs) (rowBudget ys) ∧
    ∀ A, cap ≤ A → (∀ f ∈ xs, f.2.length ≤ A) → (∀ f ∈ ys, f.2.length ≤ A) →
      ∀ f ∈ out, f.2.length ≤ A := by
  induction xs generalizing ys out with
  | nil =>
    obtain rfl := Option.some.inj merged
    simp [rowBudget]
  | cons f fs ih =>
    cases ys with
    | nil =>
      obtain rfl := Option.some.inj merged
      simp [rowBudget]
    | cons g gs =>
      simp only [merge] at merged
      split at merged
      · rename_i same
        subst g
        obtain ⟨tail,step,rfl⟩ := Option.map_eq_some_iff.mp merged
        obtain ⟨len,rows,alts⟩ := ih step
        refine ⟨?_,?_,?_⟩
        · simp only [List.length_cons]
          omega
        · simp only [rowBudget_cons]
          omega
        · intro A enough left right z hz
          rcases List.mem_cons.mp hz with rfl | rest
          · exact left z List.mem_cons_self
          · exact alts A enough (fun v hv => left v (List.mem_cons_of_mem _ hv))
              (fun v hv => right v (List.mem_cons_of_mem _ hv)) z rest
      · split at merged
        · rename_i budget
          obtain rfl := Option.some.inj merged
          refine ⟨by simp,?_,?_⟩
          · exact suffixUnion_rows (f::fs) (g::gs)
          · intro A enough _ _ z hz
            obtain rfl := List.mem_singleton.mp hz
            simp only [suffixUnion,List.length_append,expand_length]
            exact budget.trans enough
        · contradiction

theorem merge_layout {cap n : Nat} {xs ys out : Body} (merged : merge cap xs ys = some out)
    (left : Layout cap n xs) (right : Layout cap n ys) : Layout cap n out := by
  obtain ⟨len,rows,alt⟩ := merge_limits merged
  exact ⟨len.trans (max_le left.factors right.factors),rows.trans (max_le left.rows right.rows),
    alt _ (le_max_right ..) left.alternatives right.alternatives⟩

private theorem layout_of_perm {cap n : Nat} {xs ys : Body} (same : xs.Perm ys)
    (given : Layout cap n ys) : Layout cap n xs := by
  refine ⟨same.length_eq ▸ given.factors,?_,fun f hf => given.alternatives f (same.subset hf)⟩
  have rows : rowBudget xs = rowBudget ys := (same.map rowHeight).sum_eq
  exact rows ▸ given.rows

theorem mergeAll_layout {cap n : Nat} {xs ys out : Body} (merged : mergeAll cap xs ys = some out)
    (left : Layout cap n xs) (right : Layout cap n ys) : Layout cap n out := by
  unfold mergeAll at merged
  have perm := share_perm xs ys
  cases shape : share xs ys with
  | mk common rest =>
    obtain ⟨ls,rs⟩ := rest
    rw [shape] at merged perm
    exact merge_layout merged (layout_of_perm perm.1 left) (layout_of_perm perm.2 right)

def FrontierLayout (cap n : Nat) (xs : List Entry) : Prop := ∀ z ∈ xs, Layout cap n z.2

private theorem insert_layout {cap n : Nat} (z : Entry) (xs : List Entry)
    (one : Layout cap n z.2) (all : FrontierLayout cap n xs) :
    FrontierLayout cap n (insert cap z xs) := by
  induction xs with
  | nil => exact List.forall_mem_singleton.mpr one
  | cons q qs ih =>
    have head := all q List.mem_cons_self
    have rest : FrontierLayout cap n qs := fun v hv => all v (List.mem_cons_of_mem _ hv)
    by_cases same : q.1 = z.1
    · cases combined : mergeAll cap q.2 z.2 with
      | none =>
        rw [insert,ite_eq_left same,combined]
        exact List.forall_mem_cons.mpr ⟨head,ih rest⟩
      | some body =>
        rw [insert,ite_eq_left same,combined]
        exact List.forall_mem_cons.mpr ⟨mergeAll_layout combined head one,rest⟩
    · rw [insert,ite_eq_right same]
      exact List.forall_mem_cons.mpr ⟨head,ih rest⟩

private theorem consolidate_layout {cap n : Nat} (xs : List Entry) (all : FrontierLayout cap n xs) :
    FrontierLayout cap n (consolidate cap xs) := by
  induction xs with
  | nil => exact all
  | cons z zs ih =>
    exact insert_layout z _ (all z List.mem_cons_self) (ih (fun q hq => all q (List.mem_cons_of_mem _ hq)))

theorem advance_layout {cap n : Nat} (p : Stage) (xs : List Entry) (layout : FrontierLayout cap n xs) :
    FrontierLayout cap (n+1) (advance cap p xs) := by
  apply consolidate_layout
  intro z hz
  obtain ⟨q,hq,made⟩ := List.mem_flatMap.mp (List.mem_filter.mp hz).1
  have old := layout q hq
  unfold successors at made
  split at made
  · obtain rfl := List.mem_singleton.mp made
    exact project_layout _ _ (old.weaken (Nat.le_succ _))
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at made
    rcases made with rfl | rfl <;> exact project_layout _ _ (pin_layout _ _ _ old)

theorem reached_layout (cap : Nat) (ps : List Stage) :
    FrontierLayout cap ps.length (reached cap ps) := by
  have loop (remaining : List Stage) (n : Nat) (xs : List Entry) (before : FrontierLayout cap n xs) :
      FrontierLayout cap (n+remaining.length) (remaining.foldl (fun cur p => advance cap p cur) xs) := by
    induction remaining generalizing n xs with
    | nil => exact before
    | cons p rest ih =>
      simpa only [List.length_cons,List.foldl_cons,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,
        Nat.add_comm] using ih (n+1) _ (advance_layout p xs before)
  simpa only [reached,Nat.zero_add] using
    loop ps 0 [((start,start),[])] (List.forall_mem_singleton.mpr (layout_nil cap 0))

def storedRows (fs : Body) : Nat := (fs.map (fun f => (f.2.map List.length).sum)).sum

private theorem sum_le_length_mul (xs : List Nat) (b : Nat) (bounded : ∀ x ∈ xs, x ≤ b) :
    xs.sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := bounded x List.mem_cons_self
    have rest := ih (fun a ha => bounded a (List.mem_cons_of_mem _ ha))
    simpa only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm] using
      Nat.add_le_add hx rest

private theorem storedRows_le (fs : Body) (A : Nat) (all : ∀ f ∈ fs, f.2.length ≤ A) :
    storedRows fs ≤ A*rowBudget fs := by
  induction fs with
  | nil => simp [storedRows,rowBudget]
  | cons f fs ih =>
    have bound : (f.2.map List.length).sum ≤ A*rowHeight f := by
      have within : ∀ b ∈ f.2.map List.length, b ≤ rowHeight f := by
        intro b hb
        obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hb
        exact (rowHeight_le _ _).mp le_rfl F hF
      refine (sum_le_length_mul _ _ within).trans ?_
      simpa only [List.length_map] using Nat.mul_le_mul_right (rowHeight f) (all f List.mem_cons_self)
    have rest := ih (fun g hg => all g (List.mem_cons_of_mem _ hg))
    simpa only [storedRows,List.map_cons,List.sum_cons,rowBudget_cons,Nat.mul_add] using
      Nat.add_le_add bound rest

theorem reached_rows {cap : Nat} {ps : List Stage} {z : Entry} (found : z ∈ reached cap ps) :
    storedRows z.2 ≤ max 1 cap * ps.length := by
  have layout := reached_layout cap ps z found
  exact (storedRows_le _ _ layout.alternatives).trans (Nat.mul_le_mul_left _ layout.rows)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.merge_limits
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.reached_layout
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.reached_rows
