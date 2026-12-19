import AffineIntersectionRank

/-! Read only the span of the clauses with a nonempty rejection set. -/
namespace AffineIntersectionRank.Clauses

open AffineScopeJoin AffinePivotDefect AffineVolumeSAT Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]

noncomputable def normal (c : Clause V) : Submodule F₂ V := by
  classical exact Submodule.span F₂ (((c.map Prod.fst).toFinset : Finset V) : Set V)

theorem literal_in_normal {c : Clause V} {l : V × F₂} (hl : l ∈ c) : l.1 ∈ normal c := by
  classical
  exact Submodule.subset_span (List.mem_toFinset.mpr (List.mem_map_of_mem hl))

theorem normal_rank_le [FiniteDimensional F₂ V] (c : Clause V) :
    finrank F₂ (normal c) ≤ c.length := by
  classical
  unfold normal
  exact (finrank_span_finset_le_card _).trans (by simpa only [List.length_map] using
    (List.toFinset_card_le (l := c.map Prod.fst)))

noncomputable def normals (f : ClauseSet V) (i : Fin f.length) : Submodule F₂ V := normal f[i]

noncomputable def active (f : ClauseSet V) : Finset (Fin f.length) := by
  classical exact Finset.univ.filter fun i => ∃ a : Witness V, Rejects f[i] a

theorem active_exact (f : ClauseSet V) (i : Fin f.length) :
    i ∈ active f ↔ ∃ a : Witness V, Rejects f[i] a := by
  classical simp [active]

noncomputable def targets (f : ClauseSet V) (i : Fin f.length) : Section (normals f i) := by
  classical
  exact if h : ∃ a : Witness V, Rejects f[i] a then
    (Classical.choose h).comp (normals f i).subtype else 0

private theorem same_opposite {a b s : F₂} (ha : a ≠ s) (hb : b ≠ s) : a = b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases s with rfl | rfl <;> first | rfl | contradiction

private theorem values_equal {c : Clause V} {x y : Witness V} (a : Rejects c x) (b : Rejects c y) :
    x.comp (normal c).subtype = y.comp (normal c).subtype := by
  classical
  have sub : normal c ≤ LinearMap.ker (x-y) := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have same := same_opposite (a l hl) (b l hl)
    apply LinearMap.mem_ker.mpr
    change x l.1 - y l.1 = 0
    rw [same,sub_self]
  ext v
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (sub v.property))

theorem hits_exact (f : ClauseSet V) {i : Fin f.length} (hi : i ∈ active f) (x : Witness V) :
    hits (normals f) (targets f) i x ↔ Rejects f[i] x := by
  classical
  have live := (active_exact f i).mp hi
  unfold hits targets
  rw [dite_eq_left live]
  constructor
  · intro same l hl
    have eq := LinearMap.congr_fun same ⟨l.1,literal_in_normal hl⟩
    change x l.1 = Classical.choose live l.1 at eq
    rw [eq]
    exact Classical.choose_spec live l hl
  · intro rejected
    exact values_equal rejected (Classical.choose_spec live)

theorem avoiding_exact (f : ClauseSet V) (x : Witness V) :
    (∀ i ∈ active f, ¬ hits (normals f) (targets f) i x) ↔ Satisfied f x := by
  classical
  constructor
  · intro avoid c hc
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hc
    let i : Fin f.length := ⟨j,hj⟩
    change ∃ lit ∈ f[i], x lit.1 = lit.2
    by_contra absent
    have rejects : Rejects f[i] x := fun l hl eq => absent ⟨l,hl,eq⟩
    have hi := (active_exact f i).mpr ⟨x,rejects⟩
    exact avoid i hi ((hits_exact f hi x).mpr rejects)
  · intro sat i hi hit
    obtain ⟨l,hl,hx⟩ := sat f[i] (List.getElem_mem _)
    exact (hits_exact f hi x).mp hit l hl hx

noncomputable def rejectionCell [Fintype (Witness V)] (f : ClauseSet V) (xs : Finset (Fin f.length)) :
    Finset (Witness V) := by
  classical exact Finset.univ.filter fun x => ∀ i ∈ xs, Rejects f[i] x

theorem mem_rejectionCell [Fintype (Witness V)] (f : ClauseSet V) (xs : Finset (Fin f.length))
    (x : Witness V) : x ∈ rejectionCell f xs ↔ ∀ i ∈ xs, Rejects f[i] x := by
  classical simp [rejectionCell]

noncomputable def rejectionIntersections [Fintype (Witness V)] (f : ClauseSet V) :
    Finset (Finset (Witness V)) := by
  classical exact (Finset.univ.powerset.image (rejectionCell f)).filter Finset.Nonempty

theorem cell_exact [Fintype (Witness V)] (f : ClauseSet V) {xs : Finset (Fin f.length)}
    (h : xs ⊆ active f) : cell (normals f) (targets f) xs = rejectionCell f xs := by
  ext x
  rw [mem_cell,mem_rejectionCell]
  exact forall₂_congr fun i hi => hits_exact f (h hi) x

theorem intersections_exact [Fintype (Witness V)] (f : ClauseSet V) :
    intersections (normals f) (targets f) (active f) = rejectionIntersections f := by
  classical
  ext u
  constructor
  · intro h
    obtain ⟨yes,nonempty⟩ := Finset.mem_filter.mp h
    obtain ⟨xs,hxs,rfl⟩ := Finset.mem_image.mp yes
    have sub := Finset.mem_powerset.mp hxs
    rw [cell_exact f sub] at *
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨xs,Finset.mem_powerset.mpr (Finset.subset_univ _),rfl⟩,nonempty⟩
  · intro h
    obtain ⟨yes,nonempty⟩ := Finset.mem_filter.mp h
    obtain ⟨xs,_,rfl⟩ := Finset.mem_image.mp yes
    have sub : xs ⊆ active f := by
      obtain ⟨x,hx⟩ := nonempty
      exact fun i hi => (active_exact f i).mpr ⟨x,(mem_rejectionCell f xs x).mp hx i hi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨xs,Finset.mem_powerset.mpr sub,cell_exact f sub⟩,nonempty⟩

noncomputable abbrev LiveScope (f : ClauseSet V) := scope (normals f) (active f)

def Decides (f : ClauseSet V) (x : Section (LiveScope f)) : Prop :=
  ∀ (i : Fin f.length) (hi : i ∈ active f), restrict (Finset.le_sup hi) x ≠ targets f i

theorem reduced_exact (f : ClauseSet V) :
    (∃ x : Section (LiveScope f), Decides f x) ↔ ∃ a : Witness V, Satisfied f a :=
  (local_profiles_exact (normals f) (targets f) (active f)).trans (exists_congr (avoiding_exact f))

theorem reduced_three_le [FiniteDimensional F₂ V] [Fintype (Witness V)] (f : ClauseSet V)
    (width : ∀ c ∈ f,c.length ≤ 3) :
    Nat.card (Section (LiveScope f)) ≤ (rejectionIntersections f).card ^ 24 := by
  rw [← intersections_exact]
  exact profiles_three (normals f) (targets f) (active f) fun i _ =>
    (normal_rank_le f[i]).trans (width _ (List.getElem_mem _))

end AffineIntersectionRank.Clauses

#print axioms AffineIntersectionRank.Clauses.intersections_exact
#print axioms AffineIntersectionRank.Clauses.reduced_exact
#print axioms AffineIntersectionRank.Clauses.reduced_three_le
