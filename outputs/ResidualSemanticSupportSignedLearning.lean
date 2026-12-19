import ResidualSemanticSupportSignedSaturation

/-! Learn certified two-boundary clauses even when the boundary names all survive. -/
namespace CanonicalResidual.SemanticSupport.SignedLearning

open Cslib.Logic.PL SignedSaturation

def guards (k : Nat) (f : CNF Nat) : CNF Nat := ForcedFlood.guards (SignedFlood.planList k f)

def fresh (k : Nat) (f : CNF Nat) : CNF Nat := (guards k f).filter fun r => !(f.contains r)

private theorem fresh_guard {k : Nat} {f : CNF Nat} {r : Clause Nat} (h : r ∈ fresh k f) :
    r ∈ guards k f := (List.mem_filter.mp h).1

theorem fresh_binary {k : Nat} {f : CNF Nat} {r : Clause Nat} (h : r ∈ fresh k f) : r.length = 2 := by
  obtain ⟨q,used,row⟩ := List.mem_flatMap.mp (List.mem_dedup.mp (fresh_guard h))
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
  have src : r ∈ SignedFlood.summary p := row
  obtain ⟨phase,_,rfl⟩ := List.mem_map.mp src
  rfl

theorem learn_preserves_models (k : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (f ++ fresh k f : CNF Nat).eval a = true ↔ f.eval a = true := by
  rw [CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.left,fun model => ⟨model,(CNF.eval_eq_true_iff ..).mpr fun r used => ?_⟩⟩
  have implied := ForcedFlood.guards_consequence (qs := SignedFlood.planList k f)
    (fun _ h a => SignedFlood.planList_exact k f h a) model
  exact (CNF.eval_eq_true_iff ..).mp implied r (fresh_guard used)

private theorem learn_names (k : Nat) (f : CNF Nat) : (f ++ fresh k f : CNF Nat).vars ⊆ f.vars := by
  intro v hv
  obtain ⟨r,used,b,seen⟩ := CNF.mem_vars.mp hv
  rcases List.mem_append.mp used with old | new
  · exact CNF.mem_vars.mpr ⟨r,old,b,seen⟩
  · have framed : r ∈ SignedFlood.framed k f := List.mem_append_right _ (fresh_guard new)
    exact SignedFlood.framed_names k f (CNF.mem_vars.mpr ⟨r,framed,b,seen⟩)

private theorem learn_nodup {k : Nat} {f : CNF Nat} (h : f.Nodup) : (f ++ fresh k f : CNF Nat).Nodup := by
  rw [List.nodup_append]
  refine ⟨h,(List.nodup_dedup _).filter _,?_⟩
  intro r previous s next equal
  subst s
  have absent := (List.mem_filter.mp next).2
  simp at absent
  exact absent previous

private theorem learn_wide (k : Nat) (f : CNF Nat) : wideRows (f ++ fresh k f) = wideRows f := by
  have narrow : wideRows (fresh k f) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    obtain ⟨listed,wide⟩ := List.mem_filter.mp used
    simp [fresh_binary listed] at wide
  have expanded : wideRows (f ++ fresh k f) = wideRows f ++ wideRows (fresh k f) :=
    List.filter_append f (fresh k f)
  rw [expanded,narrow,List.append_nil]

def unary (k : Nat) (f : CNF Nat) : CNF Nat := (FloodClosure.saturate k f).dedup

def signed (k : Nat) (f : CNF Nat) : CNF Nat := (SignedFlood.prepare k f).dedup

def initial (k : Nat) (f : CNF Nat) : CNF Nat := unary k f.dedup

def advance (k : Nat) (f : CNF Nat) : CNF Nat :=
  let u := unary k f
  if u.numVars < f.numVars then u else
    let s := signed k f
    if s.numVars < f.numVars then s else f ++ fresh k f

private theorem dedup_bound {f g : CNF Nat} (h : StateBound f g) : StateBound f g.dedup :=
  ⟨fun _ hv => h.names (dedup_names g hv),
    (wide_sublist (List.dedup_sublist g)).trans h.wide,
    (List.dedup_sublist g).length_le.trans h.rows,
    fun r hr => h.width r (List.mem_dedup.mp hr)⟩

private theorem unary_bound {f g : CNF Nat} (k : Nat) (h : StateBound f g) : StateBound f (unary k g) := by
  have size := unary_size k g
  exact dedup_bound ⟨fun _ hv => h.names (size.1 hv),size.2.1.trans h.wide,size.2.2.trans h.rows,
    FloodClosure.saturate_width k h.width⟩

private theorem signed_bound {f g : CNF Nat} (k : Nat) (h : StateBound f g) : StateBound f (signed k g) := by
  have names : (signed k g).vars ⊆ f.vars := fun _ hv => h.names (binary_names k g (dedup_names _ hv))
  have wide : (wideRows (signed k g)).length ≤ (wideRows f).length :=
    (wide_sublist (List.dedup_sublist _)).trans ((binary_wide k g).trans h.wide)
  exact ⟨names,wide,canonical_rows names wide (List.nodup_dedup _),fun r hr =>
    SignedFlood.prepare_width k (by omega) h.width r (List.mem_dedup.mp hr)⟩

theorem initial_bound (k : Nat) (f : CNF Nat) : StateBound f (initial k f) ∧ (initial k f).Nodup :=
  ⟨dedup_bound (SignedSaturation.initial_bound k f),List.nodup_dedup _⟩

theorem advance_bound {f g : CNF Nat} (k : Nat) (h : StateBound f g ∧ g.Nodup) :
    StateBound f (advance k g) ∧ (advance k g).Nodup := by
  unfold advance
  dsimp only
  split
  · exact ⟨unary_bound k h.1,List.nodup_dedup _⟩
  split
  · exact ⟨signed_bound k h.1,List.nodup_dedup _⟩
  · have names : (g ++ fresh k g : CNF Nat).vars ⊆ f.vars := fun _ hv => h.1.names (learn_names k g hv)
    have wide := (congrArg List.length (learn_wide k g)).le.trans h.1.wide
    have unique := learn_nodup (k := k) h.2
    refine ⟨⟨names,wide,canonical_rows names wide unique,?_⟩,unique⟩
    intro r hr
    rcases List.mem_append.mp hr with old | new
    · exact h.1.width r old
    · rw [fresh_binary new]
      omega

theorem advance_sat (k : Nat) (f : CNF Nat) : (advance k f).Satisfiable ↔ f.Satisfiable := by
  unfold advance
  dsimp only
  split
  · exact (PairComponents.Barrier.dedup_sat _).trans (FloodClosure.saturate_sat k f)
  split
  · exact (PairComponents.Barrier.dedup_sat _).trans (SignedFlood.prepare_sat k f)
  · exact exists_congr (learn_preserves_models k f)

theorem advance_width (k : Nat) {f : CNF Nat} {w : Nat} (two : 2 ≤ w)
    (width : ∀ r ∈ f, r.length ≤ w) : ∀ r ∈ advance k f, r.length ≤ w := by
  unfold advance
  dsimp only
  split
  · exact fun r hr => FloodClosure.saturate_width k width r (List.mem_dedup.mp hr)
  split
  · exact fun r hr => SignedFlood.prepare_width k two width r (List.mem_dedup.mp hr)
  · intro r hr
    exact (List.mem_append.mp hr).elim (width r) (fun h => (fresh_binary h).le.trans two)

def rank (B : Nat) (f : CNF Nat) : Nat := (B+1)*f.numVars + (B - f.length)

theorem rank_of_names_drop (B : Nat) {f g : CNF Nat} (drop : g.numVars < f.numVars) :
    rank B g < rank B f := by
  have bound := Nat.mul_le_mul_left (B+1) (show g.numVars+1 ≤ f.numVars from drop)
  rw [Nat.mul_succ] at bound
  unfold rank
  omega

theorem advance_rank {k B : Nat} {f : CNF Nat} (inside : (advance k f).length ≤ B)
    (changed : advance k f ≠ f) : rank B (advance k f) < rank B f := by
  by_cases u : (unary k f).numVars < f.numVars
  · simpa only [advance,u,↓reduceIte] using rank_of_names_drop B u
  by_cases s : (signed k f).numVars < f.numVars
  · simpa only [advance,u,s,↓reduceIte] using rank_of_names_drop B s
  simp only [advance,u,s,↓reduceIte] at inside changed ⊢
  · have larger : f.length < (f ++ fresh k f).length := by
      rw [List.length_append]
      have nonempty : fresh k f ≠ [] := fun h => changed (by simp [h])
      have := List.length_pos_iff.mpr nonempty
      omega
    have names := vars_bound (learn_names k f)
    have count := Nat.mul_le_mul_left (B+1) names
    unfold rank
    omega

def fuel (f : CNF Nat) : Nat := (rowBudget f + 1) * (f.numVars + 1)

def saturate (k : Nat) (f : CNF Nat) : CNF Nat := (advance k)^[fuel f] (initial k f)

theorem iterate_bound (k n : Nat) (f : CNF Nat) :
    let g := (advance k)^[n] (initial k f)
    StateBound f g ∧ g.Nodup := by
  induction n with
  | zero => exact initial_bound k f
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using advance_bound k ih

theorem stable_with (step : CNF Nat → CNF Nat) {f : CNF Nat}
    (keeps : ∀ {g}, StateBound f g ∧ g.Nodup → StateBound f (step g) ∧ (step g).Nodup)
    (drops : ∀ {g}, (step g).length ≤ rowBudget f → step g ≠ g → rank (rowBudget f) (step g) < rank (rowBudget f) g)
    (n : Nat) {g : CNF Nat} (bound : StateBound f g ∧ g.Nodup)
    (enough : rank (rowBudget f) g ≤ n) : step (step^[n] g) = step^[n] g := by
  induction n generalizing g with
  | zero =>
    by_contra changed
    have falls := drops (keeps bound).1.rows changed
    omega
  | succ n ih =>
    by_cases stop : step g = g
    · simpa only [Function.iterate_fixed stop] using stop
    · rw [Function.iterate_succ_apply]
      have next := keeps bound
      exact ih next (Nat.lt_succ_iff.mp ((drops next.1.rows stop).trans_le enough))

theorem initial_rank (k : Nat) (f : CNF Nat) : rank (rowBudget f) (initial k f) ≤ fuel f := by
  have count := Nat.mul_le_mul_left (rowBudget f + 1) (vars_bound (initial_bound k f).1.names)
  unfold rank fuel
  rw [Nat.mul_succ]
  omega

theorem saturate_fixed (k : Nat) (f : CNF Nat) : advance k (saturate k f) = saturate k f :=
  stable_with (advance k) (fun h => advance_bound k h) (fun h => advance_rank h)
    (fuel f) (initial_bound k f) (initial_rank k f)

theorem fixed_no_fresh {k : Nat} {f : CNF Nat} (fixed : advance k f = f) : fresh k f = [] := by
  unfold advance at fixed
  dsimp only at fixed
  split at fixed
  next smaller =>
    rw [fixed] at smaller
    omega
  split at fixed
  next smaller =>
    rw [fixed] at smaller
    omega
  · have same := congrArg List.length fixed
    rw [List.length_append] at same
    exact List.length_eq_zero_iff.mp (by omega)

theorem fixed_no_edges {k : Nat} {f : CNF Nat} (fixed : advance k f = f) : SignedFlood.edges k f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro edge present
  have decreases : (signed k f).numVars < f.numVars :=
    (vars_bound (dedup_names _)).trans_lt (SignedFlood.prepare_strict present)
  by_cases sooner : (unary k f).numVars < f.numVars
  · have same : unary k f = f := by simpa [advance,sooner] using fixed
    rw [same] at sooner
    omega
  · have same : signed k f = f := by simpa [advance,sooner,decreases] using fixed
    rw [same] at decreases
    omega

theorem saturate_sat (k : Nat) (f : CNF Nat) : (saturate k f).Satisfiable ↔ f.Satisfiable := by
  unfold saturate
  generalize fuel f = n
  induction n with
  | zero => exact (PairComponents.Barrier.dedup_sat _).trans ((FloodClosure.saturate_sat k _).trans
      (PairComponents.Barrier.dedup_sat f))
  | succ n ih => rw [Function.iterate_succ_apply',advance_sat,ih]

theorem saturate_width (k : Nat) {f : CNF Nat} {w : Nat} (two : 2 ≤ w)
    (width : ∀ r ∈ f, r.length ≤ w) : ∀ r ∈ saturate k f, r.length ≤ w := by
  unfold saturate
  generalize fuel f = n
  induction n with
  | zero =>
    exact fun r hr => FloodClosure.saturate_width k
      (fun q hq => width q (List.mem_dedup.mp hq)) r (List.mem_dedup.mp hr)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact advance_width k two ih

end CanonicalResidual.SemanticSupport.SignedLearning
