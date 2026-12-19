import ResidualAffinePackingGraphNative

namespace CanonicalResidual.AffineBinaryCover.PackingThreshold

open Cslib.Logic.PL Cslib.Complexity
open ParityMajorityCover (BitField Vector)
open Module

set_option maxHeartbeats 3300000
set_option maxRecDepth 14000

/-- Saving k bits of branch count relative to the number of assignments of the direction space. -/
def CoverSavings : Set Input := {q |
  Homogeneous q.1 ∧ q.2 ≤ finrank BitField (direction q.1) ∧
    ∃ (I : Type) (_ : Fintype I) (V : Type) (fs : I → CNF V) (keep : I → Slots q.1 → V),
      Fintype.card I ≤ 2 ^ (finrank BitField (direction q.1) - q.2) ∧
      (∀ i r, r ∈ fs i → r.length ≤ 2) ∧
      ∀ a, a ∈ direction q.1 ↔ ∃ i, projected (fs i) (keep i) a}

private theorem projected_id {ι : Type} (f : CNF ι) (a : Vector ι) :
    projected f id a ↔ f.eval (writeBits a) = true := by
  constructor
  · rintro ⟨b,hb,h⟩
    have agree : b = writeBits a := funext h
    simpa only [agree] using hb
  · intro h
    exact ⟨writeBits a,h,fun _ => rfl⟩

theorem coverSavings_iff_packing (q : Input) : q ∈ CoverSavings ↔ q ∈ Packing := by
  classical
  let L := direction q.1
  obtain ⟨s,opt⟩ := exists_optimal L
  have rank : s.card ≤ finrank BitField L := by
    have bound := Submodule.finrank_mono (span_inside opt)
    rw [span_rank opt.blocks] at bound
    exact bound
  constructor
  · rintro ⟨hom,k,I,fi,V,fs,keep,bound,thin,exact'⟩
    have exactCover : ∀ a, coset L 0 a ↔ ∃ i, projected (fs i) (keep i) a := by
      intro a
      change a - 0 ∈ L ↔ _
      rw [sub_zero]
      exact exact' a
    have count := (projected_binary_cover_lower opt 0 fs keep thin exactCover).trans bound
    have exponents := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : Nat))).mp count
    change finrank BitField L - s.card ≤ finrank BitField L - q.2 at exponents
    have target : q.2 ≤ s.card := by
      change q.2 ≤ finrank BitField L at k
      omega
    obtain ⟨t,sub,card⟩ := Finset.exists_subset_card_eq target
    have packed : Blocks t :=
      ⟨fun a ha => opt.blocks.1 a (sub ha),
        fun a ha b hb neq => opt.blocks.2 a (sub ha) b (sub hb) neq⟩
    exact ⟨hom,t,packed,fun a ha => opt.inside a (sub ha),card⟩
  · rintro ⟨hom,t,packed,inside,card⟩
    have bound := opt.maximal t packed inside
    rw [card] at bound
    have exponents : finrank BitField L - s.card ≤ finrank BitField L - q.2 := by omega
    obtain ⟨I,fi,fs,size,thin,exact'⟩ := binary_cover_attained opt 0
    refine ⟨hom,bound.trans rank,I,fi,Slots q.1,fs,fun _ => id,?_,thin,?_⟩
    · rw [size]
      exact Nat.pow_le_pow_right (by decide) exponents
    · intro a
      have h := exact' a
      change a - 0 ∈ L ↔ ∃ i, (fs i).eval (writeBits a) = true at h
      simpa only [sub_zero,projected_id] using h

def CoverSavingsWidthThree : Set Input :=
  {x | x ∈ CoverSavings ∧ ∀ r ∈ x.1, r.vars.length ≤ 3}

theorem coverSavingsWidthThree_eq :
    CoverSavingsWidthThree = GraphPacking.WidthThree := by
  ext q
  change (q ∈ CoverSavings ∧ _) ↔ (q ∈ Packing ∧ _)
  rw [coverSavings_iff_packing]

theorem coverSavings_widthThree_npHard : NPHard encInput CoverSavingsWidthThree := by
  rw [coverSavingsWidthThree_eq]
  exact GraphPacking.widthThree_npHard

end CanonicalResidual.AffineBinaryCover.PackingThreshold
