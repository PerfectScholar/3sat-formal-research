import ResidualNAEColorExtension

/-! Small-set expansion bounds closure under the third member of a triple. -/
namespace CanonicalResidual.NAE

def Closed (edges : Hypergraph) (domain : Finset Nat) : Prop :=
  ∀ e ∈ edges, (e \ domain).card ≠ 1

def Internal (edges : Hypergraph) (domain : Finset Nat) : Hypergraph :=
  edges.filter (· ⊆ domain)

structure Hull (edges : Hypergraph) (seed domain : Finset Nat) : Prop where
  includes : seed ⊆ domain
  closed : Closed edges domain
  least : ∀ t : Finset Nat, seed ⊆ t → Closed edges t → domain ⊆ t
  small : domain.card ≤ 2*seed.card

private structure FiringState (edges : Hypergraph) (seed domain : Finset Nat)
    (used : Hypergraph) : Prop where
  includes : seed ⊆ domain
  contained : used ⊆ edges
  fired : ∀ e ∈ used, e ⊆ domain
  count : domain.card = seed.card + used.card
  forced : ∀ t : Finset Nat, seed ⊆ t → Closed edges t → domain ⊆ t

private theorem cannot_reach_seed_count {edges used : Hypergraph} {seed domain : Finset Nat} {limit : Nat}
    (expand : LargeUnions edges limit) (s : seed.card ≤ limit) (live : 0 < seed.card)
    (state : FiringState edges seed domain used) (equal : used.card = seed.card) : False := by
  have grow := expand used state.contained (Finset.card_pos.mp (equal.symm ▸ live)) (equal.symm ▸ s)
  have included : used.biUnion id ⊆ domain := by
    intro v hv
    obtain ⟨e,he,present⟩ := Finset.mem_biUnion.mp hv
    exact state.fired e he present
  have size := Finset.card_le_card included
  have count := state.count
  omega

private theorem fire {edges used : Hypergraph} {seed domain e : Finset Nat} {x : Nat}
    (state : FiringState edges seed domain used) (he : e ∈ edges) (single : e \ domain = {x}) :
    FiringState edges seed (insert x domain) (insert e used) := by
  have outside : x ∈ e \ domain := single.symm ▸ Finset.mem_singleton_self x
  obtain ⟨inEdge,new⟩ := Finset.mem_sdiff.mp outside
  have fresh : e ∉ used := fun found => new (state.fired e found inEdge)
  refine ⟨state.includes.trans (Finset.subset_insert _ _),
    Finset.insert_subset_iff.mpr ⟨he,state.contained⟩,?_,?_,?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with eq | prior
    · subst q
      intro v hv
      by_cases member : v ∈ domain
      · exact Finset.mem_insert_of_mem member
      · have one : v ∈ e \ domain := Finset.mem_sdiff.mpr ⟨hv,member⟩
        rw [single,Finset.mem_singleton] at one
        exact Finset.mem_insert.mpr (.inl one)
    · exact (state.fired q prior).trans (Finset.subset_insert _ _)
  · rw [Finset.card_insert_of_notMem new,Finset.card_insert_of_notMem fresh,state.count]
    omega
  · intro t incl closed
    have prev := state.forced t incl closed
    apply Finset.insert_subset_iff.mpr ⟨?_,prev⟩
    by_contra wrong
    have sub : e \ t ⊆ e \ domain := fun y hy =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,fun h => (Finset.mem_sdiff.mp hy).2 (prev h)⟩
    rw [single] at sub
    have eq : e \ t = {x} := Finset.Subset.antisymm sub
      (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨inEdge,wrong⟩))
    exact closed e he (by simp [eq])

private theorem finish {edges : Hypergraph} {seed : Finset Nat} {limit : Nat} (expand : LargeUnions edges limit)
    (bound : seed.card ≤ limit) (nonzero : 0 < seed.card) (fuel : Nat)
    (domain : Finset Nat) (used : Hypergraph) (state : FiringState edges seed domain used)
    (budget : used.card + fuel = seed.card) : ∃ final, Hull edges seed final := by
  classical
  induction fuel generalizing domain used with
  | zero =>
    exact (cannot_reach_seed_count expand bound nonzero state (by simpa using budget)).elim
  | succ fuel ih =>
    by_cases stopped : Closed edges domain
    · have count := state.count
      exact ⟨domain,state.includes,stopped,state.forced,by omega⟩
    · have found : ∃ e ∈ edges, (e \ domain).card = 1 := by
        by_contra no
        exact stopped (fun e he h => no ⟨e,he,h⟩)
      obtain ⟨e,he,only⟩ := found
      obtain ⟨x,single⟩ := Finset.card_eq_one.mp only
      have xPresent : x ∈ e \ domain := single.symm ▸ Finset.mem_singleton_self x
      obtain ⟨xe,new⟩ := Finset.mem_sdiff.mp xPresent
      have fresh : e ∉ used := fun prior => new (state.fired e prior xe)
      apply ih (insert x domain) (insert e used) (fire state he single)
      rw [Finset.card_insert_of_notMem fresh]
      omega

theorem has_hull {edges : Hypergraph} {seed : Finset Nat} {limit : Nat} (size : ThreeUniform edges)
    (expand : LargeUnions edges limit) (bound : seed.card ≤ limit) : ∃ domain, Hull edges seed domain := by
  by_cases empty : seed = ∅
  · subst seed
    refine ⟨∅,Finset.Subset.refl _,?_,fun _ _ _ => Finset.empty_subset _,by simp⟩
    intro e he
    simp [size e he]
  · have pos : 0 < seed.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    apply finish expand bound pos seed.card seed ∅
    · exact ⟨Finset.Subset.refl _,Finset.empty_subset _,by simp,by simp,fun _ h _ => h⟩
    · simp

theorem internal_bound {edges : Hypergraph} {seed domain : Finset Nat} {limit : Nat}
    (size : ThreeUniform edges) (expand : LargeUnions edges limit) (small : seed.card ≤ limit)
    (hull : Hull edges seed domain) : (Internal edges domain).card ≤ limit := by
  classical
  by_cases empty : seed.card = 0
  · have domainEmpty : domain = ∅ := Finset.card_eq_zero.mp (by have h := hull.small; omega)
    have none : Internal edges domain = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro e he sub
      have zero := Finset.card_le_card sub
      rw [domainEmpty,size e he] at zero
      simp at zero
    simp [none]
  · by_contra large
    have plenty : seed.card ≤ (Internal edges domain).card := by omega
    obtain ⟨es,sub,count⟩ := Finset.exists_subset_card_eq plenty
    have original : es ⊆ edges := sub.trans (Finset.filter_subset ..)
    have live : es.Nonempty := Finset.card_pos.mp (by omega)
    have grow := expand es original live (by omega)
    have allowed : es.biUnion id ⊆ domain := by
      intro v hv
      obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_filter.mp (sub he)).2 hv
    have countDomain := Finset.card_le_card allowed
    have bound := hull.small
    omega

theorem internal_uniform {edges : Hypergraph} {domain : Finset Nat} (size : ThreeUniform edges) :
    ThreeUniform (Internal edges domain) := fun e he => size e (Finset.mem_filter.mp he).1

theorem internal_expands {edges : Hypergraph} {domain : Finset Nat} {limit : Nat}
    (expand : LargeUnions edges limit) (small : (Internal edges domain).card ≤ limit) :
    LargeUnions (Internal edges domain) (Internal edges domain).card :=
  fun e sub nonempty n => expand e (sub.trans (Finset.filter_subset ..)) nonempty (n.trans small)

theorem closed_small_intersection {edges : Hypergraph} {domain : Finset Nat}
    (size : ThreeUniform edges) (closed : Closed edges domain) {e : Finset Nat} (he : e ∈ edges) :
    e ⊆ domain ∨ (e ∩ domain).card ≤ 1 := by
  classical
  by_cases all : e ⊆ domain
  · exact .inl all
  · refine .inr ?_
    have nonempty : (e \ domain).Nonempty := by
      obtain ⟨v,hv,other⟩ := Finset.not_subset.mp all
      exact ⟨v,Finset.mem_sdiff.mpr ⟨hv,other⟩⟩
    have positive := Finset.card_pos.mpr nonempty
    have different := closed e he
    have total := Finset.card_sdiff_add_card_inter e domain
    rw [size e he] at total
    omega

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.has_hull
#print axioms CanonicalResidual.NAE.internal_bound
