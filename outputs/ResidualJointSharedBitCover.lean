import ResidualWideSignedBlockMinimum
import ResidualAuxiliarySharing

namespace CanonicalResidual.WideAuxiliary.SharedBit

open Cslib.Logic.PL

def UsesOnly (f : CNF Nat) (scope : Finset Nat) : Prop :=
  ∀ r ∈ f, ∀ l ∈ r, l.1 ∈ scope

def Branch (f : CNF Nat) (block : Finset Nat) (x : Nat) (bit : Bool) (a : Nat → Bool) : Prop :=
  ∃ b : Nat → Bool, (∀ v ∈ block, b v = a v) ∧ b x = bit ∧ f.eval b = true

private theorem copy_model {f : CNF Nat} {scope : Finset Nat} {a b : Nat → Bool}
    (only : UsesOnly f scope) (same : ∀ v ∈ scope, a v = b v) (model : f.eval b = true) : f.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨l, on, yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r used)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l, on, (same _ (only r used l on)).trans yes⟩

theorem branch_iff_fixed {f : CNF Nat} {B A : Finset Nat} {x : Nat} {bit : Bool} {a : Nat → Bool}
    (scope : UsesOnly f (B ∪ A)) (outside : Disjoint B A) (inside : x ∈ A) :
    Branch f B x bit a ↔ FixedExtension f A x bit a := by
  classical
  constructor
  · rintro ⟨b, agrees, pinned, model⟩
    let z (v : Nat) := if v ∈ A then b v else a v
    refine ⟨z, fun v hv => by simp [z, hv], by simp [z, inside, pinned], ?_⟩
    apply copy_model scope _ model
    intro v hv
    rcases Finset.mem_union.mp hv with visible | hidden
    · have no : v ∉ A := fun h => Finset.disjoint_left.mp outside visible h
      simp [z, no, agrees v visible]
    · simp [z, hidden]
  · rintro ⟨b, agrees, pinned, model⟩
    exact ⟨b, fun v hv => agrees v (fun h => Finset.disjoint_left.mp outside hv h), pinned, model⟩

theorem branch_iff_restrict {f : CNF Nat} {B A : Finset Nat} {x : Nat} {bit : Bool} {a : Nat → Bool}
    (scope : UsesOnly f (B ∪ A)) (outside : Disjoint B A) (inside : x ∈ A) :
    Branch f B x bit a ↔ ExtendsBy (f.restrict x bit) (A.erase x) a :=
  (branch_iff_fixed scope outside inside).trans (restrict_fixed_extension inside bit a).symm

theorem branch_union {f : CNF Nat} {B A : Finset Nat} {x : Nat} {a : Nat → Bool}
    (scope : UsesOnly f (B ∪ A)) (outside : Disjoint B A) (inside : x ∈ A) :
    (∃ bit, Branch f B x bit a) ↔ ExtendsBy f A a := by
  constructor
  · rintro ⟨bit, data⟩
    obtain ⟨z, agrees, _, model⟩ := (branch_iff_fixed scope outside inside).mp data
    exact ⟨z, agrees, model⟩
  · rintro ⟨z, agrees, model⟩
    exact ⟨z x, (branch_iff_fixed scope outside inside).mpr ⟨z, agrees, rfl, model⟩⟩

theorem exterior_scope {f : CNF Nat} {B A : Finset Nat} (scope : UsesOnly f (B ∪ A)) :
    exteriorVars f A ⊆ B := by
  intro v present
  obtain ⟨inFormula, out⟩ := Finset.mem_sdiff.mp present
  obtain ⟨r, used, s, lit⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp inFormula)
  exact (Finset.mem_union.mp (scope r used (v, s) (by simpa using lit))).resolve_right out

theorem exact_pair_cover {f g : CNF Nat} {L R A D : Finset Nat} {x : Nat} {sign : Nat → Bool}
    (left : UsesOnly f (L ∪ A)) (right : UsesOnly g (R ∪ D))
    (apart : Disjoint L R) (leftOutside : Disjoint L (A ∪ D)) (rightOutside : Disjoint R (A ∪ D))
    (shared : A ∩ D = {x})
    (exact : ∀ a, ExtendsBy (f ++ g) (A ∪ D) a ↔ BlockHit L sign a ∧ BlockHit R sign a)
    (a b : Nat → Bool) : BlockHit L sign a ∧ BlockHit R sign b ↔
      ∃ bit, Branch f L x bit a ∧ Branch g R x bit b := by
  classical
  let e (v : Nat) := if v ∈ L then a v else b v
  have eqLeft (v : Nat) (member : v ∈ L) : e v = a v := by simp [e, member]
  have eqRight (v : Nat) (member : v ∈ R) : e v = b v := by
    have outside : v ∉ L := fun hv => Finset.disjoint_left.mp apart hv member
    simp [e, outside]
  have leftFree : Disjoint L A := Finset.disjoint_left.mpr fun _ hL hA =>
    Finset.disjoint_left.mp leftOutside hL (Finset.mem_union_left _ hA)
  have rightFree : Disjoint R D := Finset.disjoint_left.mpr fun _ hR hD =>
    Finset.disjoint_left.mp rightOutside hR (Finset.mem_union_right _ hD)
  have noCaptureL : Disjoint (exteriorVars f A) D := Finset.disjoint_left.mpr fun _ hF hD =>
    Finset.disjoint_left.mp leftOutside (exterior_scope left hF) (Finset.mem_union_right _ hD)
  have noCaptureR : Disjoint (exteriorVars g D) A := Finset.disjoint_left.mpr fun _ hG hA =>
    Finset.disjoint_left.mp rightOutside (exterior_scope right hG) (Finset.mem_union_left _ hA)
  have atBoth : x ∈ A ∩ D := shared.symm ▸ Finset.mem_singleton_self x
  obtain ⟨inA, inD⟩ := Finset.mem_inter.mp atBoth
  calc
    _ ↔ BlockHit L sign e ∧ BlockHit R sign e := (and_congr (blockHit_congr eqLeft) (blockHit_congr eqRight)).symm
    _ ↔ ExtendsBy (f ++ g) (A ∪ D) e := (exact e).symm
    _ ↔ _ := by
      rw [append_extensions_iff noCaptureL noCaptureR]
      constructor
      · rintro ⟨u, v, agreesL, modelL, agreesR, modelR, sharedValue⟩
        refine ⟨u x, ⟨u, ?_, rfl, modelL⟩, ⟨v, ?_, (sharedValue x atBoth).symm, modelR⟩⟩
        · intro w hw
          exact (agreesL w (fun h => Finset.disjoint_left.mp leftFree hw h)).trans (eqLeft w hw)
        · intro w hw
          exact (agreesR w (fun h => Finset.disjoint_left.mp rightFree hw h)).trans (eqRight w hw)
      · rintro ⟨bit, ⟨u, agreesL, pinL, modelL⟩, ⟨v, agreesR, pinR, modelR⟩⟩
        have atLeft : Branch f L x bit e := ⟨u, fun w hw => (agreesL w hw).trans (eqLeft w hw).symm, pinL, modelL⟩
        have atRight : Branch g R x bit e := ⟨v, fun w hw => (agreesR w hw).trans (eqRight w hw).symm, pinR, modelR⟩
        obtain ⟨u', sameL, pinL', okL⟩ := (branch_iff_fixed left leftFree inA).mp atLeft
        obtain ⟨v', sameR, pinR', okR⟩ := (branch_iff_fixed right rightFree inD).mp atRight
        refine ⟨u', v', sameL, okL, sameR, okR, ?_⟩
        intro w overlap
        have same : w = x := Finset.mem_singleton.mp (shared ▸ overlap)
        subst w
        exact pinL'.trans pinR'.symm

end CanonicalResidual.WideAuxiliary.SharedBit
