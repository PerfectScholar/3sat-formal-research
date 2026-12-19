import ResidualLocalRefutation

/-! Small-set expansion yields extension of partial NAE colourings. -/
namespace CanonicalResidual.NAE

open scoped BigOperators

abbrev Hypergraph := Finset (Finset Nat)

def ThreeUniform (edges : Hypergraph) : Prop := ∀ e ∈ edges, e.card = 3

def LargeUnions (edges : Hypergraph) (limit : Nat) : Prop :=
  ∀ t : Hypergraph, t ⊆ edges → t.Nonempty → t.card ≤ limit → 2*t.card+1 ≤ (t.biUnion id).card

def Mixed (edge : Finset Nat) (a : Nat → Bool) : Prop :=
  ∃ x ∈ edge, ∃ y ∈ edge, a x = true ∧ a y = false

def Coloring (edges : Hypergraph) (a : Nat → Bool) : Prop := ∀ e ∈ edges, Mixed e a

def Agrees (domain : Finset Nat) (a b : Nat → Bool) : Prop := ∀ v ∈ domain, b v = a v

theorem mixed_transfer {e : Finset Nat} {a b : Nat → Bool} (h : Mixed e a) (yes : Agrees e a b) :
    Mixed e b := by
  obtain ⟨x,hx,y,hy,positive,negative⟩ := h
  exact ⟨x,hx,y,hy,(yes x hx).trans positive,(yes y hy).trans negative⟩

def degree (edges : Hypergraph) (v : Nat) : Nat :=
  (edges.filter fun e => v ∈ e).card

private theorem edge_inside {edges : Hypergraph} {e : Finset Nat} (he : e ∈ edges) :
    e ⊆ edges.biUnion id :=
  fun _ hv => Finset.mem_biUnion.mpr ⟨e,he,hv⟩

theorem degree_positive {edges : Hypergraph} {v : Nat} (hv : v ∈ edges.biUnion id) :
    1 ≤ degree edges v := by
  obtain ⟨e,he,inEdge⟩ := Finset.mem_biUnion.mp hv
  exact Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,inEdge⟩⟩

theorem degree_sum (edges : Hypergraph) (vars : Finset Nat) :
    (∑ v ∈ vars, degree edges v) = ∑ e ∈ edges, (e ∩ vars).card := by
  calc
    _ = ∑ v ∈ vars, ∑ e ∈ edges, if v ∈ e then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro _ _
      rw [← Finset.sum_filter]
      simp [degree]
    _ = ∑ e ∈ edges, ∑ v ∈ vars, if v ∈ e then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      have same : (vars.filter fun v => v ∈ e) = e ∩ vars := by ext v; simp [and_comm]
      simp [same]

theorem degree_total (edges : Hypergraph) (size : ThreeUniform edges) :
    (∑ v ∈ edges.biUnion id, degree edges v) = 3 * edges.card := by
  rw [degree_sum]
  have value e (he : e ∈ edges) : (e ∩ edges.biUnion id).card = 3 := by
    rw [Finset.inter_eq_left.mpr (edge_inside he), size e he]
  rw [Finset.sum_congr rfl value]
  simp [Nat.mul_comm]

private theorem seen_bound (edges : Hypergraph) (s : Finset Nat)
    (active : ∀ e ∈ edges, (e ∩ s).card ≤ 1) :
    ((edges.biUnion id) ∩ s).card ≤ edges.card := by
  let known := (edges.biUnion id) ∩ s
  calc
    known.card = ∑ _ ∈ known, (1 : Nat) := by simp
    _ ≤ ∑ v ∈ known, degree edges v :=
      Finset.sum_le_sum fun v hv => degree_positive (Finset.mem_inter.mp hv).1
    _ = ∑ e ∈ edges, (e ∩ known).card := degree_sum _ _
    _ ≤ ∑ _ ∈ edges, (1 : Nat) := by
      apply Finset.sum_le_sum
      intro e he
      refine (Finset.card_le_card (show e ∩ known ⊆ e ∩ s from ?_)).trans (active e he)
      intro v hv
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
        (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).2⟩
    _ = edges.card := by simp

private theorem leaf_or_many_assigned (edges : Hypergraph) (s : Finset Nat)
    (size : ThreeUniform edges) (expands : 2*edges.card+1 ≤ (edges.biUnion id).card) :
    (∃ e ∈ edges, ∃ v ∈ e, v ∉ s ∧ degree edges v = 1) ∨
      edges.card+2 ≤ ((edges.biUnion id) ∩ s).card := by
  classical
  by_cases leaf : ∃ e ∈ edges, ∃ v ∈ e, v ∉ s ∧ degree edges v = 1
  · exact .inl leaf
  · apply Or.inr
    let vertices := edges.biUnion id
    let free := vertices \ s
    let assigned := vertices ∩ s
    have freeDegree (v) (hv : v ∈ free) : 2 ≤ degree edges v := by
      obtain ⟨seen,new⟩ := Finset.mem_sdiff.mp hv
      have positive := degree_positive seen
      obtain ⟨e,he,inEdge⟩ := Finset.mem_biUnion.mp seen
      have notOne : degree edges v ≠ 1 := fun eq => leaf ⟨e,he,v,inEdge,new,eq⟩
      omega
    have freeSum : 2*free.card ≤ ∑ v ∈ free, degree edges v := by
      have sum := Finset.sum_le_sum (s := free) freeDegree
      simpa [Nat.mul_comm] using sum
    have knownSum : assigned.card ≤ ∑ v ∈ assigned, degree edges v := by
      simpa using Finset.sum_le_sum (s := assigned)
        (fun v hv => degree_positive (Finset.mem_inter.mp hv).1)
    have parts : free.card + assigned.card = vertices.card := Finset.card_sdiff_add_card_inter _ _
    have subset : assigned ⊆ vertices := Finset.inter_subset_left
    have same : vertices \ assigned = free := by
      ext v
      simp only [assigned,free,Finset.mem_sdiff,Finset.mem_inter]
      tauto
    have sums := Finset.sum_sdiff (f := degree edges) subset
    rw [same,degree_total edges size] at sums
    change 2*edges.card+1 ≤ vertices.card at expands
    change edges.card+2 ≤ assigned.card
    omega

private theorem one_edge_leaf {edges : Hypergraph} (h : edges.card = 1) (s : Finset Nat)
    (openEdge : ∀ e ∈ edges, ¬ e ⊆ s) :
    ∃ e ∈ edges, ∃ v ∈ e, v ∉ s ∧ degree edges v = 1 := by
  obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp h
  have outside : ∃ v ∈ e, v ∉ s := by
    by_contra nope
    apply openEdge e (by simp)
    intro v hv
    by_contra hNot
    exact nope ⟨v,hv,hNot⟩
  obtain ⟨v,hv,no⟩ := outside
  have keeps : ({e} : Hypergraph).filter (fun q => v ∈ q) = {e} := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    obtain rfl := Finset.mem_singleton.mp hq
    exact hv
  exact ⟨e,by simp,v,hv,no,by simp [degree,keeps]⟩

theorem leaf_occurs_once {edges : Hypergraph} {e : Finset Nat} {v : Nat}
    (he : e ∈ edges) (inEdge : v ∈ e) (one : degree edges v = 1) :
    ∀ q ∈ edges.erase e, v ∉ q := by
  have same : ({e} : Hypergraph) = edges.filter (fun q => v ∈ q) :=
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨he,inEdge⟩))
      (by simpa only [degree,Finset.card_singleton] using one.le)
  intro q hq used
  have member : q ∈ (edges.filter fun q => v ∈ q) :=
    Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hq).2,used⟩
  rw [← same,Finset.mem_singleton] at member
  exact (Finset.mem_erase.mp hq).1 member

private theorem satisfies_with_leaf {a : Nat → Bool} {edge : Finset Nat} {v : Nat}
    (size : 2 ≤ edge.card) (leaf : v ∈ edge) :
    ∃ b : Bool, Mixed edge (Function.update a v b) := by
  have count : ({v} : Finset Nat).card < edge.card := by simp only [Finset.card_singleton]; omega
  obtain ⟨w,inside,outside⟩ := Finset.exists_mem_notMem_of_card_lt_card count
  have ne : w ≠ v := by simpa using outside
  refine ⟨!(a w),?_⟩
  cases bit : a w
  · exact ⟨v,leaf,w,inside,by simp,by simp [Function.update_of_ne ne,bit]⟩
  · exact ⟨w,inside,v,leaf,by simp [Function.update_of_ne ne,bit],by simp⟩

theorem leaf_off_boundary (edges : Hypergraph) (boundary : Finset Nat)
    (size : ThreeUniform edges) (live : edges.Nonempty)
    (expand : 2 * edges.card + 1 ≤ (edges.biUnion id).card) (small : boundary.card ≤ 2) :
    ∃ e ∈ edges, ∃ v ∈ e, v ∉ boundary ∧ (edges.filter fun q => v ∈ q).card = 1 := by
  apply (leaf_or_many_assigned edges boundary size expand).resolve_right
  intro many
  have atMost := Finset.card_le_card
    (Finset.inter_subset_right : (edges.biUnion id) ∩ boundary ⊆ boundary)
  have positive := Finset.card_pos.mpr live
  omega

theorem boundary_count_without_leaf (edges : Hypergraph) (boundary : Finset Nat)
    (size : ThreeUniform edges) (expand : 2 * edges.card + 1 ≤ (edges.biUnion id).card)
    (closed : ¬ ∃ e ∈ edges, ∃ v ∈ e, v ∉ boundary ∧ degree edges v = 1) :
    edges.card + 2 ≤ ((edges.biUnion id) ∩ boundary).card :=
  (leaf_or_many_assigned edges boundary size expand).resolve_left closed

theorem mixed_at_private_name {a : Nat → Bool} {e : Finset Nat} {v : Nat}
    (size : 2 ≤ e.card) (used : v ∈ e) : ∃ bit : Bool, Mixed e (Function.update a v bit) :=
  satisfies_with_leaf size used

theorem leaf_when_one_pin_per_support (edges : Hypergraph) (s : Finset Nat)
    (size : ThreeUniform edges) (expands : 2*edges.card+1 ≤ (edges.biUnion id).card)
    (active : ∀ e ∈ edges, (e ∩ s).card ≤ 1) :
    ∃ e ∈ edges, ∃ v ∈ e, v ∉ s ∧ degree edges v = 1 := by
  apply (leaf_or_many_assigned edges s size expands).resolve_right
  have bound := seen_bound edges s active
  omega

theorem no_leaf_of_minimal_noncolorable (edges : Hypergraph) (size : ThreeUniform edges)
    (uncolorable : ¬ ∃ a, Coloring edges a) (proper : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a)
    {e : Finset Nat} (he : e ∈ edges) {v : Nat} (hv : v ∈ e) :
    (edges.filter fun q => v ∈ q).card ≠ 1 := by
  intro one
  obtain ⟨a,old⟩ := proper e he
  obtain ⟨b,mixed⟩ := satisfies_with_leaf (by rw [size e he]; decide) hv (a := a)
  apply uncolorable
  refine ⟨Function.update a v b,fun q hq => ?_⟩
  by_cases eq : q = e
  · exact eq.symm ▸ mixed
  · have rest := Finset.mem_erase.mpr ⟨eq,hq⟩
    apply mixed_transfer (old q rest)
    intro w hw
    have different : w ≠ v := fun same => leaf_occurs_once he hv one q rest (same ▸ hw)
    exact Function.update_of_ne different b a

private theorem extend_coloring_masked (edges : Hypergraph) (s skip : Finset Nat) (a : Nat → Bool)
    (size : ThreeUniform edges) (expands : LargeUnions edges edges.card)
    (nondegenerate : ∀ e ∈ edges, 2 ≤ (e \ skip).card)
    (known : ∀ e ∈ edges, e \ skip ⊆ s → Mixed (e \ skip) a)
    (sparse : (s ∪ skip).card ≤ 3 ∨ ∀ e ∈ edges, e \ skip ⊆ s ∨ (e ∩ (s ∪ skip)).card ≤ 1) :
    ∃ b, Agrees s a b ∧ ∀ e ∈ edges, Mixed (e \ skip) b := by
  classical
  induction edges using Finset.strongInduction with
  | H edges ih =>
    by_cases empty : edges = ∅
    · subst edges
      exact ⟨a,fun _ _ => rfl,by simp⟩
    have live : edges.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
    have remove (e) (he : e ∈ edges) : ∃ b, Agrees s a b ∧ ∀ q ∈ edges.erase e, Mixed (q \ skip) b := by
      refine ih (edges.erase e) (Finset.erase_ssubset he) ?_ ?_ ?_ ?_ ?_
      · exact fun q hq => size q (Finset.erase_subset e edges hq)
      · exact fun t sub nonempty small => expands t (sub.trans (Finset.erase_subset e edges)) nonempty
          (small.trans (Finset.card_le_card (Finset.erase_subset e edges)))
      · exact fun q hq => nondegenerate q (Finset.erase_subset e edges hq)
      · exact fun q hq => known q (Finset.erase_subset e edges hq)
      · exact sparse.imp id (fun h q hq => h q (Finset.erase_subset e edges hq))
    by_cases already : ∃ e ∈ edges, e \ skip ⊆ s
    · obtain ⟨e,he,inside⟩ := already
      obtain ⟨b,agrees,colors⟩ := remove e he
      refine ⟨b,agrees,fun q hq => ?_⟩
      by_cases eq : q = e
      · subst q
        exact mixed_transfer (known e he inside) (fun v hv => agrees v (inside hv))
      · exact colors q (Finset.mem_erase.mpr ⟨eq,hq⟩)
    have stillOpen : ∀ e ∈ edges, ¬ e \ skip ⊆ s := fun e he h => already ⟨e,he,h⟩
    have leaf : ∃ e ∈ edges, ∃ v ∈ e, v ∉ s ∪ skip ∧ degree edges v = 1 := by
      by_cases one : edges.card = 1
      · apply one_edge_leaf one (s ∪ skip)
        intro e he all
        apply stillOpen e he
        intro v hv
        obtain ⟨inside,off⟩ := Finset.mem_sdiff.mp hv
        exact (Finset.mem_union.mp (all inside)).resolve_right off
      · apply (leaf_or_many_assigned edges (s ∪ skip) size
          (expands edges (fun _ h => h) live le_rfl)).resolve_right
        intro many
        rcases sparse with small | each
        · have knownLe : ((edges.biUnion id) ∩ (s ∪ skip)).card ≤ (s ∪ skip).card :=
            Finset.card_le_card Finset.inter_subset_right
          have pos := Finset.card_pos.mpr live
          omega
        · have knownLe := seen_bound edges (s ∪ skip) (fun e he => (each e he).resolve_left (stillOpen e he))
          omega
    obtain ⟨e,he,v,hv,unset,one⟩ := leaf
    obtain ⟨b,agrees,colors⟩ := remove e he
    have active : v ∈ e \ skip := Finset.mem_sdiff.mpr ⟨hv,fun h => unset (Finset.mem_union_right _ h)⟩
    obtain ⟨bit,last⟩ := satisfies_with_leaf (nondegenerate e he) active (a := b)
    refine ⟨Function.update b v bit,fun w hw => ?_,fun q hq => ?_⟩
    · have ne : w ≠ v := fun eq => unset (Finset.mem_union_left _ (eq ▸ hw))
      rw [Function.update_of_ne ne,agrees w hw]
    · by_cases same : q = e
      · exact same.symm ▸ last
      · have other := Finset.mem_erase.mpr ⟨same,hq⟩
        apply mixed_transfer (colors q other)
        intro w hw
        have ne : w ≠ v := fun eq => leaf_occurs_once he hv one q other (eq ▸ (Finset.mem_sdiff.mp hw).1)
        exact Function.update_of_ne ne bit b

theorem extend_coloring (edges : Hypergraph) (s : Finset Nat) (a : Nat → Bool)
    (size : ThreeUniform edges) (expands : LargeUnions edges edges.card)
    (known : ∀ e ∈ edges, e ⊆ s → Mixed e a)
    (sparse : s.card ≤ 3 ∨ ∀ e ∈ edges, e ⊆ s ∨ (e ∩ s).card ≤ 1) :
    ∃ b, Agrees s a b ∧ Coloring edges b := by
  simpa only [Finset.sdiff_empty, Coloring] using
    extend_coloring_masked edges s ∅ a size expands
      (fun e he => by simp [size e he])
      (by simpa only [Finset.sdiff_empty] using known)
      (by simpa only [Finset.sdiff_empty,Finset.union_empty] using sparse)

/-- Delete one vertex from the tests and keep up to two other values fixed. -/
theorem extend_coloring_away (edges : Hypergraph) (s : Finset Nat) (a : Nat → Bool) (v : Nat)
    (size : ThreeUniform edges) (expands : LargeUnions edges edges.card) (small : s.card ≤ 2)
    (known : ∀ e ∈ edges, e.erase v ⊆ s → Mixed (e.erase v) a) :
    ∃ b, Agrees s a b ∧ ∀ e ∈ edges, Mixed (e.erase v) b := by
  have nondegenerate (e : Finset Nat) (he : e ∈ edges) : 2 ≤ (e.erase v).card := by
    by_cases seen : v ∈ e
    · rw [Finset.card_erase_of_mem seen,size e he]
    · rw [Finset.erase_eq_of_notMem seen,size e he]
      decide
  have bound := Finset.card_union_le s ({v} : Finset Nat)
  rw [Finset.card_singleton] at bound
  simpa only [Finset.sdiff_singleton_eq_erase] using
    extend_coloring_masked edges s {v} a size expands
      (by simpa only [Finset.sdiff_singleton_eq_erase] using nondegenerate)
      (by simpa only [Finset.sdiff_singleton_eq_erase] using known) (.inl (by omega))

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.extend_coloring
#print axioms CanonicalResidual.NAE.extend_coloring_away
