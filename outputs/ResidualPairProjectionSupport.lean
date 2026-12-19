import ResidualPairExactRowEntry

/-! Exact functional support of the projection of two variables in a ternary CNF. -/
namespace CanonicalResidual.PairProjectionSupport

open Cslib.Logic.PL
open PairProjection (Input phase localProjection)

def eval (p : Input) (a : Nat → Bool) : Bool :=
  (JointPivot.pool p).any (fun g => g.eval a)

theorem eval_eq (p : Input) (a : Nat → Bool) : eval p a = (localProjection p).eval a :=
  Bool.eq_iff_iff.mpr ((List.any_eq_true.trans (JointPivot.pool_eval p a)))

theorem agree_on_source {p : Input} {a b : Nat → Bool} (h : ∀ v ∈ p.1.vars,a v = b v) :
    eval p a = eval p b := by
  have phaseSame (x y : Bool) : (phase p x y).eval a = (phase p x y).eval b := by
    apply CNF.eval_congr
    intro v used
    obtain ⟨r,hr,sign,lit⟩ := CNF.mem_vars.mp used
    obtain ⟨c,hc,sub⟩ := PairCoveredErase.phase_parent hr
    exact h v (CNF.mem_vars.mpr ⟨c,(PairUniversalErase.local_mem.mp hc).1,sign,sub lit⟩)
  simp only [eval,JointPivot.pool,List.any_cons,List.any_nil,phaseSame]

def slice (p : Input) (v : Nat) (b : Bool) : List (CNF Nat) :=
  (JointPivot.pool p).map (fun g => g.restrict v b)

theorem slice_eval (p : Input) (v : Nat) (b : Bool) (a : Nat → Bool) :
    ((slice p v b).any fun g => g.eval a) = eval p (Function.update a v b) := by
  simp [slice,eval,List.any_map,Function.comp_def,CNF.eval_restrict]

theorem slice_length (p : Input) (v : Nat) (b : Bool) : (slice p v b).length = 4 := by
  simp [slice,JointPivot.pool]

theorem slice_width {p : Input} (width : ∀ r ∈ p.1,r.length ≤ 3) (v : Nat) (b : Bool)
    {g : CNF Nat} (hg : g ∈ slice p v b) : ∀ r ∈ g,r.length ≤ 2 := by
  obtain ⟨bank,used,rfl⟩ := List.mem_map.mp hg
  have narrow : ∀ r ∈ bank,r.length ≤ 2 := by
    simp only [JointPivot.pool,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;> exact PairProjection.local_phase_binary p _ _ width
  intro r hr
  obtain ⟨old,here,_,rfl⟩ := CNF.mem_restrict.mp hr
  exact (List.length_filter_le ..).trans (narrow old here)

def impliesSlice (p : Input) (v : Nat) (src dst : Bool) : Bool :=
  (slice p v src).all fun g => JointPhaseCover.covers (g,slice p v dst)

theorem impliesSlice_exact {p : Input} (width : ∀ r ∈ p.1,r.length ≤ 3)
    (v : Nat) (src dst : Bool) : impliesSlice p v src dst = true ↔ ∀ a : Nat → Bool,
      eval p (Function.update a v src) = true → eval p (Function.update a v dst) = true := by
  simp only [impliesSlice,List.all_eq_true]
  constructor
  · intro all a model
    rw [← slice_eval,List.any_eq_true] at model
    rw [← slice_eval,List.any_eq_true]
    obtain ⟨g,used,good⟩ := model
    exact (JointPhaseCover.covers_spec _ _ (by simp [slice_length]) (slice_width width v src used)).mp
      (all g used) a good
  · intro formula g used
    apply (JointPhaseCover.covers_spec _ _ (by simp [slice_length]) (slice_width width v src used)).mpr
    intro a model
    have good := formula a (by rw [← slice_eval]; exact List.any_eq_true.mpr ⟨g,used,model⟩)
    rw [← slice_eval,List.any_eq_true] at good
    exact good

def sensitive (p : Input) (v : Nat) : Bool :=
  !(impliesSlice p v false true && impliesSlice p v true false)

theorem insensitive_iff {p : Input} (width : ∀ r ∈ p.1,r.length ≤ 3) (v : Nat) :
    sensitive p v = false ↔ ∀ a : Nat → Bool, eval p (Function.update a v false) =
      eval p (Function.update a v true) := by
  simp only [sensitive,Bool.not_eq_false',Bool.and_eq_true,impliesSlice_exact width]
  exact ⟨fun ⟨out,back⟩ a => Bool.eq_iff_iff.mpr ⟨out a,back a⟩,
    fun h => ⟨fun a => (Bool.eq_iff_iff.mp (h a)).mp,fun a => (Bool.eq_iff_iff.mp (h a)).mpr⟩⟩

def support (p : Input) : List Nat := p.1.distinctVars.filter (sensitive p)

theorem support_nodup (p : Input) : (support p).Nodup := by
  exact (CNF.nodup_distinctVars p.1).filter _

theorem support_exact {p : Input} (width : ∀ r ∈ p.1,r.length ≤ 3) (v : Nat) :
    v ∈ support p ↔ ∃ a : Nat → Bool,
      eval p (Function.update a v false) ≠ eval p (Function.update a v true) := by
  constructor
  · intro used
    have on : sensitive p v = true := (List.mem_filter.mp used).2
    apply not_forall.mp
    intro no
    rw [(insensitive_iff width v).mpr no] at on
    contradiction
  · rintro ⟨a,different⟩
    refine List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr ?_,?_⟩
    · by_contra miss
      exact different (agree_on_source (p:=p) fun u used => by
        have other : u ≠ v := fun h => miss (h ▸ used)
        simp [Function.update_of_ne other])
    · cases test : sensitive p v
      · exact (different ((insensitive_iff width v).mp test a)).elim
      · rfl

theorem update_outside_support {p : Input} (width : ∀ r ∈ p.1,r.length ≤ 3)
    {v : Nat} (off : v ∉ support p) (a : Nat → Bool) (b : Bool) :
    eval p (Function.update a v b) = eval p a := by
  have eq : eval p (Function.update a v false) = eval p (Function.update a v true) := by
    by_contra h
    exact off ((support_exact width v).mpr ⟨a,h⟩)
  have same : eval p (Function.update a v b) = eval p (Function.update a v (a v)) := by
    cases ha : a v <;> cases b
    · rfl
    · exact eq.symm
    · exact eq
    · rfl
  simpa only [Function.update_eq_self] using same

theorem agree_on_support {p : Input} (width : ∀ r ∈ p.1,r.length ≤ 3)
    {a b : Nat → Bool} (agrees : ∀ v ∈ support p,a v = b v) : eval p a = eval p b := by
  classical
  let changeOn (vs : List Nat) (v : Nat) := if v ∈ vs then b v else a v
  have fixed (vs : List Nat) : eval p (changeOn vs) = eval p a := by
    induction vs with
    | nil =>
      have same : changeOn [] = a := by funext v; simp [changeOn]
      rw [same]
    | cons v vs ih =>
      have patch : changeOn (v::vs) = Function.update (changeOn vs) v (b v) := by
        funext u
        by_cases eq : u = v
        · subst u
          simp [changeOn]
        · simp [changeOn,eq]
      rw [patch]
      by_cases used : v ∈ support p
      · have same : b v = changeOn vs v := by simp [changeOn,agrees v used]
        rw [same,Function.update_eq_self,ih]
      · exact (update_outside_support width used _ _).trans ih
  exact (fixed p.1.distinctVars).symm.trans (agree_on_source (fun v used =>
    ite_eq_left (CNF.mem_distinctVars.mpr used)))

theorem support_contained {p : Input} {g : CNF Nat} (width : ∀ r ∈ p.1,r.length ≤ 3)
    (rep : ∀ a : Nat → Bool, g.eval a = eval p a) : support p ⊆ g.vars := by
  intro v used
  obtain ⟨a,distinct⟩ := (support_exact width v).mp used
  by_contra miss
  apply distinct
  rw [← rep,← rep]
  apply CNF.eval_congr
  intro u hu
  have ne : u ≠ v := fun h => miss (h ▸ hu)
  simp [Function.update_of_ne ne]

theorem support_bound {p : Input} {g : CNF Nat} {k w : Nat}
    (width : ∀ r ∈ p.1,r.length ≤ 3) (rep : ∀ a : Nat → Bool,g.eval a = eval p a)
    (few : g.length ≤ k) (small : ∀ r ∈ g,r.length ≤ w) : (support p).length ≤ k*w := by
  have size (f : CNF Nat) (fit : ∀ r ∈ f,r.length ≤ w) : f.vars.length ≤ f.length * w := by
    induction f with
    | nil => simp [CNF.vars]
    | cons r f ih =>
      have tail := ih (fun c hc => fit c (List.mem_cons_of_mem _ hc))
      have row := fit r List.mem_cons_self
      simp only [CNF.vars,List.flatten_cons,List.length_append,List.length_map,List.length_cons,
        Nat.add_mul,Nat.one_mul] at tail ⊢
      omega
  exact ((support_nodup p).length_le_of_subset (support_contained width rep)).trans
    ((size g small).trans (Nat.mul_le_mul_right _ few))

end CanonicalResidual.PairProjectionSupport
