
import Mathlib.Combinatorics.Hall.Finite

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets.MatchingCover

variable {Row Slot : Type} [DecidableEq Row] [DecidableEq Slot]

/-- The rows are allowed to change their representatives on every query. -/
def Admits (neighbors : Row → Finset Slot) (required : Finset Row) : Prop :=
  ∀ active ⊆ required, active.card ≤ (active.biUnion neighbors).card

theorem admits_iff_matching (neighbors : Row → Finset Slot) (required : Finset Row) :
    Admits neighbors required ↔
      ∃ pick : required → Slot, Function.Injective pick ∧ ∀ i, pick i ∈ neighbors i.val := by
  classical
  constructor
  · intro yes
    apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i : required => neighbors i.val)).mp
    intro active
    let rows := active.image (fun i : required => i.val)
    have inside : rows ⊆ required := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact i.property
    have bound := yes rows inside
    simpa only [rows,Finset.image_biUnion,Finset.card_image_of_injective _ Subtype.val_injective] using bound
  · rintro ⟨pick,unique,available⟩ active inside
    let use (i : active) := pick ⟨i.val,inside i.property⟩
    have inj : Function.Injective use := by
      intro x y eq
      exact Subtype.ext (congrArg (fun z : required => z.val) (unique eq))
    have subset : (Finset.univ.image use) ⊆ active.biUnion neighbors := by
      intro s hs
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_biUnion.mpr ⟨i.val,i.property,available ⟨i.val,inside i.property⟩⟩
    simpa only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe] using Finset.card_le_card subset

omit [DecidableEq Row] in
theorem admits_down {neighbors : Row → Finset Slot} {A B : Finset Row}
    (inside : A ⊆ B) (ok : Admits neighbors B) : Admits neighbors A :=
  fun S sub => ok S (sub.trans inside)

/-- The fixed mandatory rows participate in the Hall test and may be rematched. -/
theorem anchored_exchange (neighbors : Row → Finset Slot) (mandatory : Finset Row)
    {center left right : Row} (separate : left ≠ right)
    (single : Admits neighbors (insert center mandatory))
    (double : Admits neighbors (insert left (insert right mandatory))) :
    Admits neighbors (insert left (insert center mandatory)) ∨
      Admits neighbors (insert right (insert center mandatory)) := by
  classical
  by_contra fail
  push Not at fail
  obtain ⟨noL,noR⟩ := fail
  unfold Admits at noL noR
  push Not at noL noR
  obtain ⟨L,inL,defL⟩ := noL
  obtain ⟨R,inR,defR⟩ := noR
  let base := insert center mandatory
  have interBase : L ∩ R ⊆ base := by
    intro v inBoth
    obtain ⟨l,r⟩ := Finset.mem_inter.mp inBoth
    rcases Finset.mem_insert.mp (inL l) with eq | stays
    · subst v
      exact (Finset.mem_insert.mp (inR r)).resolve_left separate
    · exact stays
  have within := single (L ∩ R) interBase
  have neighInter : (L ∩ R).biUnion neighbors ⊆ L.biUnion neighbors ∩ R.biUnion neighbors :=
    Finset.subset_inter
      (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_left)
      (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.inter_subset_right)
  have cardInter := Finset.card_le_card neighInter
  have addRows := Finset.card_union_add_card_inter L R
  have addSlots := Finset.card_union_add_card_inter (L.biUnion neighbors) (R.biUnion neighbors)
  rw [← Finset.union_biUnion] at addSlots
  have removesAtMostOne : (L ∪ R).card ≤ ((L ∪ R).erase center).card + 1 := by
    by_cases on : center ∈ L ∪ R
    · exact (Finset.card_erase_add_one on).symm.le
    · rw [Finset.erase_eq_of_notMem on]
      omega
  have spare : (L ∪ R).erase center ⊆ insert left (insert right mandatory) := by
    intro v hv
    obtain ⟨different,inUnion⟩ := Finset.mem_erase.mp hv
    rcases Finset.mem_union.mp inUnion with there | there
    · rcases Finset.mem_insert.mp (inL there) with eq | inBase
      · exact Finset.mem_insert.mpr (.inl eq)
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_insert.mpr
          (.inr ((Finset.mem_insert.mp inBase).resolve_left different))))
    · rcases Finset.mem_insert.mp (inR there) with eq | inBase
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_insert.mpr (.inl eq)))
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_insert.mpr
          (.inr ((Finset.mem_insert.mp inBase).resolve_left different))))
  have hall := double _ spare
  have shrunk := Finset.card_le_card
    (Finset.biUnion_subset_biUnion_of_subset_left neighbors (Finset.erase_subset center (L ∪ R)))
  omega

#print axioms admits_iff_matching
#print axioms anchored_exchange

end CanonicalResidual.ChainMatching.Resource.PrivateTickets.MatchingCover
