import ResidualChoiceHallInducedExact

/-! A single matching and a ranked alternating forest certify that every row lies in
the maximum-deficit Hall core. This avoids independently recomputing a matching after
each possible deletion. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe

open ConflictTransversal ConflictTransversal.ClassRelaxation
open HallCore Finset

theorem maximum_set_closed {q : Input} (shape : Shape q) (m : Matching (system q shape))
    (s : Finset (At q))
    (tight : gap (colors q) s = (q.1.1.length - m.colors.card : Nat)) :
    (∀ i : At q, (∀ c, m.row c ≠ i) → i ∈ s) ∧
      (∀ i ∈ s, ∀ c : {c // c ∈ m.colors}, c.val ∈ colors q i → m.row c ∈ s) := by
  classical
  let owners : Finset (At q) := m.colors.attach.image m.row
  let localColors := m.colors.attach.filter (fun c => m.row c ∈ s)
  let used := localColors.image Subtype.val
  have ownersSize : owners.card = m.colors.card := by
    simp only [owners,card_image_of_injective _ m.distinct,card_attach]
  have localOwners : localColors.image m.row = s ∩ owners := by
    ext i
    constructor
    · intro present
      obtain ⟨c,hc,rfl⟩ := mem_image.mp present
      exact mem_inter.mpr ⟨(mem_filter.mp hc).2,mem_image.mpr ⟨c,(mem_filter.mp hc).1,rfl⟩⟩
    · intro present
      obtain ⟨hs,own⟩ := mem_inter.mp present
      obtain ⟨c,hc,rfl⟩ := mem_image.mp own
      exact mem_image.mpr ⟨c,mem_filter.mpr ⟨hc,hs⟩,rfl⟩
  have usedSize : used.card = (s ∩ owners).card := by
    rw [← localOwners,card_image_of_injective _ m.distinct]
    exact card_image_of_injective _ Subtype.val_injective
  have within : used ⊆ neighbors (colors q) s := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    have color : a.val ∈ colors q (m.row a) := by
      rw [← m.correct a]
      exact offered_color shape _ (m.offered a)
    exact mem_biUnion.mpr ⟨m.row a,(mem_filter.mp ha).2,color⟩
  have freeWithin : s \ owners ⊆ univ \ owners := by
    intro i used
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp used).2⟩
  have freeSize : (univ \ owners).card = q.1.1.length - m.colors.card := by
    rw [card_sdiff_of_subset (subset_univ owners),ownersSize,card_univ,Fintype.card_fin]
  have splitSize : (s \ owners).card + used.card = s.card := by
    rw [usedSize,card_sdiff]
    have sub := card_le_card (inter_subset_left : s ∩ owners ⊆ s)
    have interEq : owners ∩ s = s ∩ owners := inter_comm _ _
    rw [interEq]
    omega
  have left := card_le_card freeWithin
  have right := card_le_card within
  rw [gap] at tight
  have freeEq : s \ owners = univ \ owners :=
    eq_of_subset_of_card_le freeWithin (by omega)
  have usedEq : used = neighbors (colors q) s :=
    eq_of_subset_of_card_le within (by omega)
  constructor
  · intro i noOwner
    have away : i ∉ owners := by
      intro hit
      obtain ⟨c,_,hit⟩ := mem_image.mp hit
      exact noOwner c hit
    have there : i ∈ univ \ owners := mem_sdiff.mpr ⟨mem_univ _,away⟩
    exact (mem_sdiff.mp (freeEq.symm ▸ there)).1
  · intro i hi c hits
    have found : c.val ∈ neighbors (colors q) s := mem_biUnion.mpr ⟨i,hi,hits⟩
    obtain ⟨x,hx,key⟩ := mem_image.mp (usedEq.symm ▸ found)
    have eq : x = c := Subtype.ext key
    subst x
    exact (mem_filter.mp hx).2

theorem fullCore_of_rank {q : Input} (shape : Shape q) (m : Matching (system q shape))
    (largest : ∀ n : Matching (system q shape), n.colors.card ≤ m.colors.card)
    (positive : 0 < q.1.1.length - m.colors.card) (rank : At q → Nat)
    (paths : ∀ i : At q, (∀ c, m.row c ≠ i) ∨
      ∃ j : At q, ∃ c : {c // c ∈ m.colors}, rank j < rank i ∧ m.row c = i ∧ c.val ∈ colors q j) :
    fullCore q = List.range q.1.1.length := by
  let d := q.1.1.length - m.colors.card
  obtain ⟨s,tight,least⟩ := HallCore.exists_least (ordinary_gap shape m largest)
  have closed := maximum_set_closed shape m s tight
  have covered (i : At q) : i ∈ s := by
    induction h : rank i using Nat.strong_induction_on generalizing i with
    | ind n smaller =>
      rcases paths i with free | ⟨parent,c,before,assigned,color⟩
      · exact closed.1 i free
      · exact assigned ▸ closed.2 parent (smaller (rank parent) (h ▸ before) parent rfl) c color
  have shows (i : At q) : i.val ∈ core q d :=
    (core_exact (ordinary_gap shape m largest).1 tight least i).mpr (covered i)
  rw [fullCore_eq shape m largest]
  change core q d = _
  have nonzero : d ≠ 0 := Nat.ne_of_gt positive
  rw [core,ite_eq_right nonzero]
  apply List.filter_eq_self.mpr
  intro i hi
  have included := shows ⟨i,List.mem_range.mp hi⟩
  rw [core,ite_eq_right nonzero,List.mem_filter] at included
  exact included.2

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe
