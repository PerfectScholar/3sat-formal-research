import ResidualJointSharedBitCover

namespace CanonicalResidual.WideAuxiliary.SharedBit

open Cslib.Logic.PL

/-! A full product covered by two rectangles has a full projection on at least
one branch. When both rectangles are inhabited, both projected unions are exact. -/
theorem two_branch_cover {X Y : Type} {P : X → Prop} {Q : Y → Prop}
    {L : Bool → X → Prop} {R : Bool → Y → Prop}
    (pLive : ∃ a, P a) (qLive : ∃ b, Q b)
    (cover : ∀ a b, P a ∧ Q b ↔ ∃ bit, L bit a ∧ R bit b) :
    ((∀ a, (∃ bit, L bit a) ↔ P a) ∧ (∀ b, (∃ bit, R bit b) ↔ Q b) ∧
      ((∀ a, L false a ↔ P a) ∨ (∀ b, R true b ↔ Q b))) ∨
      ∃ bit, (∀ a, L bit a ↔ P a) ∧ (∀ b, R bit b ↔ Q b) := by
  classical
  let inhabited (bit : Bool) := (∃ a, L bit a) ∧ (∃ b, R bit b)
  obtain ⟨a₀, p₀⟩ := pLive
  obtain ⟨b₀, q₀⟩ := qLive
  by_cases both : ∀ bit, inhabited bit
  · have leftSound (bit : Bool) (a : X) (yes : L bit a) : P a := by
      obtain ⟨b, witness⟩ := (both bit).2
      exact ((cover a b).mpr ⟨bit, yes, witness⟩).1
    have rightSound (bit : Bool) (b : Y) (yes : R bit b) : Q b := by
      obtain ⟨a, witness⟩ := (both bit).1
      exact ((cover a b).mpr ⟨bit, witness, yes⟩).2
    left
    refine ⟨fun a => ⟨fun ⟨bit, yes⟩ => leftSound bit a yes, ?_⟩,
      fun b => ⟨fun ⟨bit, yes⟩ => rightSound bit b yes, ?_⟩, ?_⟩
    · intro hit
      obtain ⟨bit, yes, _⟩ := (cover a b₀).mp ⟨hit, q₀⟩
      exact ⟨bit, yes⟩
    · intro hit
      obtain ⟨bit, _, yes⟩ := (cover a₀ b).mp ⟨p₀, hit⟩
      exact ⟨bit, yes⟩
    · by_cases complete : ∀ a, P a → L false a
      · exact Or.inl (fun a => ⟨leftSound false a, complete a⟩)
      · right
        push Not at complete
        obtain ⟨a, hit, misses⟩ := complete
        intro b
        refine ⟨rightSound true b, ?_⟩
        intro hitR
        obtain ⟨bit, yesL, yesR⟩ := (cover a b).mp ⟨hit, hitR⟩
        cases bit
        · exact (misses yesL).elim
        · exact yesR
  · push Not at both
    obtain ⟨bit, dead⟩ := both
    have active (a : X) (b : Y) : P a ∧ Q b ↔ L (!bit) a ∧ R (!bit) b := by
      constructor
      · intro hits
        obtain ⟨k, yesL, yesR⟩ := (cover a b).mp hits
        have different : k ≠ bit := fun h => dead ⟨⟨a, h ▸ yesL⟩, ⟨b, h ▸ yesR⟩⟩
        have same := (by decide : ∀ x y : Bool, x ≠ y → x = !y) _ _ different
        exact ⟨same ▸ yesL, same ▸ yesR⟩
      · exact fun hits => (cover a b).mpr ⟨!bit, hits⟩
    have ⟨l₀, r₀⟩ := (active a₀ b₀).mp ⟨p₀, q₀⟩
    exact Or.inr ⟨!bit,
      fun a => ⟨fun yes => ((active a b₀).mpr ⟨yes, r₀⟩).1, fun hit => ((active a b₀).mp ⟨hit, q₀⟩).1⟩,
      fun b => ⟨fun yes => ((active a₀ b).mpr ⟨l₀, yes⟩).2, fun hit => ((active a₀ b).mp ⟨p₀, hit⟩).2⟩⟩

private theorem original_minimum {f : CNF Nat} {B A : Finset Nat} {x : Nat} {sign : Nat → Bool}
    (scope : UsesOnly f (B ∪ A)) (outside : Disjoint B A) (member : x ∈ A)
    (size : 6 ≤ B.card) (width : ∀ r ∈ f, r.length ≤ 3)
    (exact : ∀ a, (∃ bit, Branch f B x bit a) ↔ BlockHit B sign a) : 3 ≤ A.card :=
  signed_block_needs_three size outside (fun a => (branch_union scope outside member).symm.trans (exact a)) width

private theorem pinned_minimum {f : CNF Nat} {B A : Finset Nat} {x : Nat} {sign : Nat → Bool}
    (scope : UsesOnly f (B ∪ A)) (outside : Disjoint B A) (member : x ∈ A)
    (size : 6 ≤ B.card) (width : ∀ r ∈ f, r.length ≤ 3) (bit : Bool)
    (exact : ∀ a, Branch f B x bit a ↔ BlockHit B sign a) : 4 ≤ A.card := by
  have outErase : Disjoint B (A.erase x) := Finset.disjoint_left.mpr fun _ seen hd =>
    Finset.disjoint_left.mp outside seen (Finset.mem_erase.mp hd).2
  have min := signed_block_needs_three size outErase
    (fun a => (branch_iff_restrict scope outside member (bit := bit)).symm.trans (exact a))
    (restrict_preserves_width width x bit)
  rw [Finset.card_erase_of_mem member] at min
  omega

theorem one_shared_side_minima {f g : CNF Nat} {L R A D : Finset Nat} {x : Nat} {sign : Nat → Bool}
    (left : UsesOnly f (L ∪ A)) (right : UsesOnly g (R ∪ D))
    (apart : Disjoint L R) (leftOutside : Disjoint L (A ∪ D)) (rightOutside : Disjoint R (A ∪ D))
    (shared : A ∩ D = {x}) (largeL : 6 ≤ L.card) (largeR : 6 ≤ R.card)
    (widthL : ∀ r ∈ f, r.length ≤ 3) (widthR : ∀ r ∈ g, r.length ≤ 3)
    (exact : ∀ a, ExtendsBy (f ++ g) (A ∪ D) a ↔ BlockHit L sign a ∧ BlockHit R sign a) :
    (4 ≤ A.card ∧ 3 ≤ D.card) ∨ (3 ≤ A.card ∧ 4 ≤ D.card) := by
  have atBoth : x ∈ A ∩ D := shared.symm ▸ Finset.mem_singleton_self x
  obtain ⟨inA, inD⟩ := Finset.mem_inter.mp atBoth
  have outL : Disjoint L A := Finset.disjoint_left.mpr fun _ present used =>
    Finset.disjoint_left.mp leftOutside present (Finset.mem_union_left _ used)
  have outR : Disjoint R D := Finset.disjoint_left.mpr fun _ present used =>
    Finset.disjoint_left.mp rightOutside present (Finset.mem_union_right _ used)
  have hit (B : Finset Nat) (large : 6 ≤ B.card) : ∃ a, BlockHit B sign a := by
    obtain ⟨v, inside⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    exact ⟨sign, v, inside, rfl⟩
  have split := two_branch_cover (hit L largeL) (hit R largeR)
    (exact_pair_cover left right apart leftOutside rightOutside shared exact)
  have pinnedLeft := pinned_minimum (sign := sign) left outL inA largeL widthL
  have pinnedRight := pinned_minimum (sign := sign) right outR inD largeR widthR
  rcases split with ⟨leftExact, rightExact, fixed⟩ | ⟨bit, leftExact, rightExact⟩
  · have minL := original_minimum left outL inA largeL widthL leftExact
    have minR := original_minimum right outR inD largeR widthR rightExact
    rcases fixed with pinL | pinR
    · exact Or.inl ⟨pinnedLeft false pinL, minR⟩
    · exact Or.inr ⟨minL, pinnedRight true pinR⟩
  · exact Or.inl ⟨pinnedLeft bit leftExact, (by decide : 3 ≤ 4).trans (pinnedRight bit rightExact)⟩

theorem one_shared_needs_six {f g : CNF Nat} {L R A D : Finset Nat} {x : Nat} {sign : Nat → Bool}
    (left : UsesOnly f (L ∪ A)) (right : UsesOnly g (R ∪ D))
    (apart : Disjoint L R) (leftOutside : Disjoint L (A ∪ D)) (rightOutside : Disjoint R (A ∪ D))
    (shared : A ∩ D = {x}) (largeL : 6 ≤ L.card) (largeR : 6 ≤ R.card)
    (widthL : ∀ r ∈ f, r.length ≤ 3) (widthR : ∀ r ∈ g, r.length ≤ 3)
    (exact : ∀ a, ExtendsBy (f ++ g) (A ∪ D) a ↔ BlockHit L sign a ∧ BlockHit R sign a) :
    6 ≤ (A ∪ D).card := by
  have count := Finset.card_union_add_card_inter A D
  rw [shared, Finset.card_singleton] at count
  rcases one_shared_side_minima left right apart leftOutside rightOutside shared largeL largeR widthL widthR exact
    with sides | sides
  · omega
  · omega

end CanonicalResidual.WideAuxiliary.SharedBit

#print axioms CanonicalResidual.WideAuxiliary.SharedBit.two_branch_cover
#print axioms CanonicalResidual.WideAuxiliary.SharedBit.one_shared_needs_six
