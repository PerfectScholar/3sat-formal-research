import ResidualAuxiliarySharing

/-! Sharing requires compatible witnesses. Independent minimal encodings require disjoint auxiliaries. -/
namespace CanonicalResidual.WideAuxiliary

open Cslib.Logic.PL

def RepresentsPair (f : CNF Nat) (aux : Finset Nat) (left right : Clause Nat) : Prop :=
  ∀ a, ExtendsBy f aux a ↔ Clause.eval a left = true ∧ Clause.eval a right = true

theorem minimal_append_iff_disjoint {f g : CNF Nat} {xs ys : Finset Nat} {left right : Clause Nat}
    (exactF : Represents f xs left) (exactG : Represents g ys right)
    (widthF : ∀ r ∈ f, r.length ≤ 3) (widthG : ∀ r ∈ g, r.length ≤ 3)
    (minF : ∀ h zs, (∀ r ∈ h, r.length ≤ 3) → Represents h zs left → xs.card ≤ zs.card)
    (minG : ∀ h zs, (∀ r ∈ h, r.length ≤ 3) → Represents h zs right → ys.card ≤ zs.card)
    (independent : Disjoint (exteriorVars f xs) (exteriorVars g ys))
    (leftNoCapture : Disjoint (exteriorVars f xs) ys) (rightNoCapture : Disjoint (exteriorVars g ys) xs) :
    RepresentsPair (f ++ g) (xs ∪ ys) left right ↔ Disjoint xs ys := by
  constructor
  · intro joined
    apply Finset.disjoint_left.mpr
    intro x inX inY
    have noF : ¬ Represents (f.restrict x false) (xs.erase x) left := by
      intro fits
      have lower := minF _ _ (restrict_preserves_width widthF x false) fits
      have smaller := Finset.card_erase_of_mem inX
      have nonempty := Finset.card_pos.mpr ⟨x,inX⟩
      omega
    have noG : ¬ Represents (g.restrict x true) (ys.erase x) right := by
      intro fits
      have lower := minG _ _ (restrict_preserves_width widthG x true) fits
      have smaller := Finset.card_erase_of_mem inY
      have nonempty := Finset.card_pos.mpr ⟨x,inY⟩
      omega
    obtain ⟨a,yesF,yesG,fail⟩ := opposite_forcing_breaks_append inX inY exactF exactG
      independent leftNoCapture rightNoCapture noF noG
    exact fail ((joined a).mpr ⟨yesF,yesG⟩)
  · intro disjoint a
    rw [append_extensions_iff leftNoCapture rightNoCapture]
    constructor
    · rintro ⟨b,c,sameB,onB,sameC,onC,_⟩
      exact ⟨(exactF a).mp ⟨b,sameB,onB⟩,(exactG a).mp ⟨c,sameC,onC⟩⟩
    · rintro ⟨yesF,yesG⟩
      obtain ⟨b,sameB,onB⟩ := (exactF a).mpr yesF
      obtain ⟨c,sameC,onC⟩ := (exactG a).mpr yesG
      refine ⟨b,c,sameB,onB,sameC,onC,?_⟩
      intro x shared
      obtain ⟨inX,inY⟩ := Finset.mem_inter.mp shared
      exact (Finset.disjoint_left.mp disjoint inX inY).elim

theorem append_exact_with_shared_bit {f g : CNF Nat} {xs ys : Finset Nat} {left right : Clause Nat}
    {x : Nat} (exactF : Represents f xs left) (exactG : Represents g ys right)
    (sharedAtMost : xs ∩ ys ⊆ {x}) (leftNoCapture : Disjoint (exteriorVars f xs) ys)
    (rightNoCapture : Disjoint (exteriorVars g ys) xs)
    (q : (Nat → Bool) → Bool)
    (extendsF : ∀ a, Clause.eval a left = true → FixedExtension f xs x (q a) a)
    (extendsG : ∀ a, Clause.eval a right = true → FixedExtension g ys x (q a) a) :
    RepresentsPair (f ++ g) (xs ∪ ys) left right := by
  intro a
  rw [append_extensions_iff leftNoCapture rightNoCapture]
  constructor
  · rintro ⟨b,c,sameB,onB,sameC,onC,_⟩
    exact ⟨(exactF a).mp ⟨b,sameB,onB⟩,(exactG a).mp ⟨c,sameC,onC⟩⟩
  · rintro ⟨yesF,yesG⟩
    obtain ⟨b,sameB,bitB,onB⟩ := extendsF a yesF
    obtain ⟨c,sameC,bitC,onC⟩ := extendsG a yesG
    refine ⟨b,c,sameB,onB,sameC,onC,?_⟩
    intro v member
    have equal : v = x := Finset.mem_singleton.mp (sharedAtMost member)
    subst v
    exact bitB.trans bitC.symm

end CanonicalResidual.WideAuxiliary

#print axioms CanonicalResidual.WideAuxiliary.minimal_append_iff_disjoint
#print axioms CanonicalResidual.WideAuxiliary.append_exact_with_shared_bit
