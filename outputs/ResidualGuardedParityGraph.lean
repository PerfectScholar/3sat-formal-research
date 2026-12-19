import ResidualJointParitySpan

/-! The incidence span of enabled edges equals the even vectors on every reachable component. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityGraph

open AffinePivotDefect (F₂ bit_cases)
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Word (V : Type) := V → F₂

def Adj (edges : Finset (V × V)) (u v : V) : Prop := (u,v) ∈ edges ∨ (v,u) ∈ edges
abbrev Reach (edges : Finset (V × V)) := Relation.ReflTransGen (Adj edges)

noncomputable def component (edges : Finset (V × V)) (v : V) : Finset V := by
  classical exact Finset.univ.filter (Reach edges v)

omit [DecidableEq V] in
theorem mem_component (edges : Finset (V × V)) (u v : V) : v ∈ component edges u ↔ Reach edges u v := by
  simp only [component,Finset.mem_filter,Finset.mem_univ,true_and]

def Closed (edges : Finset (V × V)) (s : Finset V) : Prop := ∀ e ∈ edges, e.1 ∈ s ↔ e.2 ∈ s

omit [DecidableEq V] in
theorem component_closed (edges : Finset (V × V)) (u : V) : Closed edges (component edges u) := by
  rintro ⟨v,w⟩ he
  simp only [mem_component]
  exact ⟨fun h => h.tail (Or.inl he),fun h => h.tail (Or.inr he)⟩

omit [DecidableEq V] in
private theorem component_subset {edges : Finset (V × V)} {s : Finset V} {u : V}
    (closed : Closed edges s) (inside : u ∈ s) : component edges u ⊆ s := by
  have step (v : V) (reach : Reach edges u v) : v ∈ s := by
    induction reach with
    | refl => exact inside
    | @tail v w _ here ih =>
      rcases here with a | a
      · exact (closed (v,w) a).mp ih
      · exact (closed (w,v) a).mpr ih
  intro v hv
  exact step v ((mem_component edges u v).mp hv)

def Balanced (edges : Finset (V × V)) (z : Word V) : Prop := ∀ u, ∑ v ∈ component edges u, z v = 0

private theorem closed_sum {edges : Finset (V × V)} {z : Word V} (even : Balanced edges z)
    (s : Finset V) (closed : Closed edges s) : ∑ v ∈ s, z v = 0 := by
  classical
  suffices all : ∀ n (s : Finset V), s.card = n → Closed edges s → ∑ v ∈ s, z v = 0 from all _ s rfl closed
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s card ok
    by_cases empty : s = ∅
    · simp [empty]
    obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    let k := component edges u
    have sub : k ⊆ s := component_subset ok hu
    have positive : k.card > 0 := Finset.card_pos.mpr ⟨u,(mem_component edges u u).mpr .refl⟩
    have cap : k.card ≤ s.card := Finset.card_le_card sub
    have less : (s \ k).card < n := by
      rw [Finset.card_sdiff_of_subset sub]
      omega
    have tail : Closed edges (s \ k) := by
      intro e he
      have adjacent : e.1 ∈ k ↔ e.2 ∈ k := component_closed edges u e he
      simp only [Finset.mem_sdiff,ok e he,adjacent]
    have remains := ih _ less (s \ k) rfl tail
    have combined := Finset.sum_sdiff (f := z) sub
    have zero : ∑ v ∈ k, z v = 0 := even u
    rw [remains,zero,zero_add] at combined
    exact combined.symm

noncomputable def basisBit (v : V) : Word V := Pi.single v 1

noncomputable def edgeVector (e : V × V) : Word V := basisBit e.1 + basisBit e.2

def sumAt (s : Finset V) : Word V →ₗ[F₂] F₂ := ∑ v ∈ s, LinearMap.proj v

omit [Fintype V] [DecidableEq V] in
theorem sumAt_apply (s : Finset V) (z : Word V) : sumAt s z = ∑ u ∈ s, z u := by
  simp [sumAt,LinearMap.sum_apply]

omit [Fintype V] in
theorem sumAt_basis (s : Finset V) (x : V) : sumAt s (basisBit x) = if x ∈ s then 1 else 0 := by
  classical
  rw [sumAt_apply]
  by_cases hx : x ∈ s
  · rw [Finset.sum_eq_single x]
    · simp [basisBit,hx]
    · intro v _ diff
      simp [basisBit,Ne.symm diff]
    · exact fun no => (no hx).elim
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro v hv
    have neq : x ≠ v := fun eq => hx (eq ▸ hv)
    simp [basisBit,neq]

private theorem expand_word (z : Word V) : z = ∑ v, z v • basisBit v := by
  classical
  funext w
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single w]
  · simp [basisBit]
  · intro v _ ne
    simp [basisBit,Ne.symm ne]
  · simp

private theorem add_zero_iff (x y : F₂) : x+y = 0 ↔ x=y := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;> decide

omit [Fintype V] [DecidableEq V] in
private theorem reach_symm {edges : Finset (V × V)} {u v : V} (path : Reach edges u v) :
    Reach edges v u := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.head (Or.symm step)

theorem pair_balanced_iff_reach (edges : Finset (V × V)) (u v : V) :
    Balanced edges (edgeVector (u,v)) ↔ Reach edges u v := by
  constructor
  · intro even
    by_contra unreachable
    have self : u ∈ component edges u := (mem_component ..).mpr .refl
    have absent : v ∉ component edges u := fun h => unreachable ((mem_component ..).mp h)
    have h := even u
    rw [← sumAt_apply,edgeVector,map_add,sumAt_basis,sumAt_basis] at h
    simp [self,absent] at h
  · intro path w
    have together : u ∈ component edges w ↔ v ∈ component edges w := by
      rw [mem_component,mem_component]
      exact ⟨fun p => p.trans path,fun p => p.trans (reach_symm path)⟩
    change ∑ x ∈ component edges w, edgeVector (u,v) x = 0
    rw [← sumAt_apply,edgeVector,map_add,sumAt_basis,sumAt_basis,add_zero_iff]
    simp only [together]

theorem incidence_span_exact (edges : Finset (V × V)) (z : Word V) :
    z ∈ Submodule.span F₂ (edgeVector '' (↑edges : Set (V × V))) ↔ Balanced edges z := by
  classical
  let W := Submodule.span F₂ (edgeVector '' (↑edges : Set (V × V)))
  constructor
  · intro includes u
    let k := component edges u
    have all : W ≤ LinearMap.ker (sumAt k) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e,he,rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [edgeVector,map_add,sumAt_basis,sumAt_basis]
      have closed := component_closed edges u e he
      by_cases x : e.1 ∈ k
      · have y : e.2 ∈ k := closed.mp x
        simp only [x,y,ite_true]
        decide
      · have y : e.2 ∉ k := fun m => x (closed.mpr m)
        simp [x,y]
    have zero := LinearMap.mem_ker.mp (all includes)
    simpa only [sumAt_apply,k] using zero
  · intro even
    by_contra excluded
    obtain ⟨f,nonzero,vanishes⟩ := Submodule.exists_dual_map_eq_bot_of_notMem excluded inferInstance
    let s := (Finset.univ : Finset V).filter fun v => f (basisBit v) = 1
    have closed : Closed edges s := by
      intro e he
      have h : f (edgeVector e) ∈ W.map f := ⟨_,Submodule.subset_span ⟨e,he,rfl⟩,rfl⟩
      change W.map f = ⊥ at vanishes
      rw [vanishes,Submodule.mem_bot,edgeVector,map_add,add_zero_iff] at h
      simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,h]
    have total : ∑ v ∈ s, z v = 0 := closed_sum even s closed
    have value : f z = ∑ v ∈ s, z v := by
      rw [show f z = f (∑ v, z v • basisBit v) from congrArg f (expand_word z),map_sum]
      simp only [map_smul,smul_eq_mul,s,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      rcases bit_cases (f (basisBit v)) with h | h <;> simp [h]
    exact nonzero (value.trans total)

end CanonicalResidual.PhaseJoin.GuardedParityGraph

#print axioms CanonicalResidual.PhaseJoin.GuardedParityGraph.incidence_span_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityGraph.pair_balanced_iff_reach
