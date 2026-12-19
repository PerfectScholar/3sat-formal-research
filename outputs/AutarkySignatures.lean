import AutarkyComponentSearch

/-! A conflict is identified by its two normalized deletion outcomes. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch Cslib.Logic.PL Finset

theorem prepare_mono (f : CNF Nat) {a b : Finset Nat} (sub : a ⊆ b) :
    prepare f a ⊆ prepare f b :=
  prepare_greatest f (prepare_fixed f a) ((prepare_subset f a).trans sub)

theorem prepare_inter_prepare (f : CNF Nat) (a b : Finset Nat) :
    prepare f (a ∩ prepare f b) = prepare f (a ∩ b) := by
  apply Finset.Subset.antisymm
  · apply prepare_mono f
    intro p hp
    obtain ⟨first, second⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_inter.mpr ⟨first, prepare_subset f b second⟩
  · apply prepare_greatest f (prepare_fixed f (a ∩ b))
    intro p hp
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (prepare_subset f _ hp)).1,
      prepare_mono f (Finset.inter_subset_right : a ∩ b ⊆ b) hp⟩

private theorem prepare_restrict_erase (f : CNF Nat) {small large : Finset Nat}
    (sub : small ⊆ large) (p : Nat) :
    prepare f (small ∩ prepare f (large.erase p)) = prepare f (small.erase p) := by
  rw [prepare_inter_prepare]
  congr 1
  ext q
  simp only [Finset.mem_inter, Finset.mem_erase]
  exact ⟨fun ⟨inSmall, differs, _⟩ => ⟨differs, inSmall⟩,
    fun ⟨differs, inSmall⟩ => ⟨inSmall, differs, sub inSmall⟩⟩

/-- Its order is immaterial for identifying conflicts with the same two branches. -/
def splitSignature (f : CNF Nat) (allowed : Finset Nat) (v : Nat) : Finset (Finset Nat) :=
  {prepare f (allowed.erase (original v)), prepare f (allowed.erase (complement v))}

def signatureRank (f : CNF Nat) (allowed : Finset Nat) : Nat :=
  ((conflicts f allowed).image (splitSignature f allowed)).card

theorem signatureRank_le_conflicts (f : CNF Nat) (allowed : Finset Nat) :
    signatureRank f allowed ≤ (conflicts f allowed).card := Finset.card_image_le

private def restrictSignature (f : CNF Nat) (small : Finset Nat)
    (outcomes : Finset (Finset Nat)) : Finset (Finset Nat) :=
  outcomes.image (fun outcome => prepare f (small ∩ outcome))

private theorem signature_under_restriction (f : CNF Nat) {small large : Finset Nat}
    (sub : small ⊆ large) (v : Nat) :
    restrictSignature f small (splitSignature f large v) = splitSignature f small v := by
  simp only [restrictSignature, splitSignature, Finset.image_insert, Finset.image_singleton, prepare_restrict_erase f sub]

private theorem signature_image_subset (f : CNF Nat) {small large : Finset Nat}
    (sub : small ⊆ large) (pool : Finset (Finset (Finset Nat)))
    (inside : ∀ v ∈ conflicts f small, splitSignature f large v ∈ pool) :
    (conflicts f small).image (splitSignature f small) ⊆ pool.image (restrictSignature f small) := by
  intro outcomes hs
  obtain ⟨v, live, rfl⟩ := Finset.mem_image.mp hs
  exact Finset.mem_image.mpr ⟨_, inside v live, signature_under_restriction f sub v⟩

theorem signatureRank_mono (f : CNF Nat) {small large : Finset Nat} (sub : small ⊆ large) :
    signatureRank f small ≤ signatureRank f large := by
  let pool := (conflicts f large).image (splitSignature f large)
  have cover := signature_image_subset f sub pool (fun v hv =>
    Finset.mem_image_of_mem _ (conflicts_mono f sub hv))
  exact (Finset.card_le_card cover).trans Finset.card_image_le

private theorem no_conflict_in_outcome {f : CNF Nat} {large child : Finset Nat} {v : Nat}
    {outcome : Finset Nat} (listed : outcome ∈ splitSignature f large v) (contained : child ⊆ outcome) :
    v ∉ conflicts f child := by
  intro live
  have both := (mem_conflicts.mp live).2
  simp only [splitSignature, Finset.mem_insert, Finset.mem_singleton] at listed
  rcases listed with rfl | rfl
  · exact (Finset.mem_erase.mp (prepare_subset f _ (contained both.1))).1 rfl
  · exact (Finset.mem_erase.mp (prepare_subset f _ (contained both.2))).1 rfl

theorem signatureRank_decreases {f : CNF Nat} {large child : Finset Nat} {pivot : Nat}
    (active : pivot ∈ conflicts f large) {outcome : Finset Nat}
    (listed : outcome ∈ splitSignature f large pivot) (contained : child ⊆ outcome) :
    signatureRank f child < signatureRank f large := by
  let dropped := splitSignature f large pivot
  let signatures := (conflicts f large).image (splitSignature f large)
  have present : dropped ∈ signatures := Finset.mem_image_of_mem _ active
  have sub : child ⊆ large := by
    simp only [splitSignature, Finset.mem_insert, Finset.mem_singleton] at listed
    rcases listed with rfl | rfl <;>
      exact contained.trans ((prepare_subset f _).trans (Finset.erase_subset _ _))
  have survives (v : Nat) (live : v ∈ conflicts f child) :
      splitSignature f large v ∈ signatures.erase dropped := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ (conflicts_mono f sub live)⟩
    intro equal
    exact no_conflict_in_outcome (show outcome ∈ splitSignature f large v from equal.symm ▸ listed) contained live
  have sizes := (Finset.card_le_card (signature_image_subset f sub _ survives)).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem present] at sizes
  have positive := Finset.card_pos.mpr ⟨dropped, present⟩
  change signatures.card > ((conflicts f child).image (splitSignature f child)).card
  omega

theorem probeMemoStep_signature_branches {f : CNF Nat} {eligible : Finset Nat} {children : List (Finset Nat)}
    (step : probeMemoStep f eligible = .branch children) :
    ∃ a b, children = [a, b] ∧ signatureRank f a < signatureRank f eligible ∧
      signatureRank f b < signatureRank f eligible := by
  rw [probeMemoStep_eq] at step
  cases raw : memoStep f (prepare f eligible) with
  | answer b => simp [raw] at step
  | branch before =>
    obtain ⟨v, chosen, eq⟩ := memoStep_branch raw
    let ready := close f (prepare f eligible)
    have sub : ready ⊆ eligible := (close_subset f _).trans (prepare_subset f eligible)
    have active : v ∈ conflicts f eligible := conflicts_mono f sub chosen
    let first := prepare f (close f (ready.erase (original v)))
    let second := prepare f (close f (ready.erase (complement v)))
    have shape : before.map (prepare f) = children := by simpa [raw] using step
    have finalShape : children = [first, second] := by
      rw [eq] at shape
      exact shape.symm
    have reduces (p : Nat) :
        prepare f (close f (ready.erase p)) ⊆ prepare f (eligible.erase p) :=
      prepare_mono f ((close_subset f _).trans (Finset.erase_subset_erase p sub))
    have left : prepare f (eligible.erase (original v)) ∈ splitSignature f eligible v := by simp [splitSignature]
    have right : prepare f (eligible.erase (complement v)) ∈ splitSignature f eligible v := by simp [splitSignature]
    exact ⟨first, second, finalShape, signatureRank_decreases active left (reduces _),
      signatureRank_decreases active right (reduces _)⟩

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.prepare_inter_prepare
#print axioms AutarkyConflictSearch.signatureRank_mono
#print axioms AutarkyConflictSearch.probeMemoStep_signature_branches
