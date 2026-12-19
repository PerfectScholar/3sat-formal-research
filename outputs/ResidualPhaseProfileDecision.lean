import ResidualPhaseProfileClip
import Mathlib.Data.Fintype.Powerset

/-! Compile the bounded kernel into a deterministic native recognizer for factored phase inputs. -/
namespace CanonicalResidual.PhaseProfiles

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev PhaseCode (k : Nat) := Nat → Fin 4 → (Fin k → Bool) → Bool
abbrev Coordinates (xs : List Nat) (k : Nat) := Fin xs.length × Fin k

private def readModels (xs : List Nat) (ok : PhaseCode k) (a : Coordinates xs k → Bool) : Bool :=
  decide (∃ p : Fin 4, ∀ i : Fin xs.length, ok xs[i] p (fun j => a (i,j)) = true)

private theorem readModels_spec (xs : List Nat) (ok : PhaseCode k) (a : Coordinates xs k → Bool) :
    readModels xs ok a = true ↔ Models (fun i : Fin xs.length => xs[i]) (fun t p v => ok t p v = true) a := by
  simp [readModels,Models]

private def extendTest (xs : List Nat) (ok : PhaseCode k) (a : Coordinates xs k → Bool)
    (test : Finset (Coordinates xs k)) : Bool :=
  decide (∃ b : Coordinates xs k → Bool, readModels xs ok b = true ∧ ∀ x ∈ test, b x = a x)

private theorem extendTest_spec (xs : List Nat) (ok : PhaseCode k) (a : Coordinates xs k → Bool)
    (test : Finset (Coordinates xs k)) : extendTest xs ok a test = true ↔
    ∃ b, Models (fun i : Fin xs.length => xs[i]) (fun t p v => ok t p v = true) b ∧ ∀ x ∈ test, b x = a x := by
  have check : extendTest xs ok a test = true ↔ ∃ b, readModels xs ok b = true ∧ ∀ x ∈ test, b x = a x :=
    decide_eq_true_iff
  rw [check]
  simp only [readModels_spec]

private def closeTest (w : Nat) (xs : List Nat) (ok : PhaseCode k) (a : Coordinates xs k → Bool) : Bool :=
  decide (∀ test : Finset (Coordinates xs k), test.card ≤ w → extendTest xs ok a test = true)

private theorem closeTest_spec (w : Nat) (xs : List Nat) (ok : PhaseCode k) (a : Coordinates xs k → Bool) :
    closeTest w xs ok a = true ↔
    ClosedAt w (Models (fun i : Fin xs.length => xs[i]) (fun t p v => ok t p v = true)) a := by
  have check : closeTest w xs ok a = true ↔
      ∀ test : Finset (Coordinates xs k), test.card ≤ w → extendTest xs ok a test = true := decide_eq_true_iff
  rw [check]
  simp only [ClosedAt,extendTest_spec]

def finiteWidth (k w : Nat) (ok : PhaseCode k) (xs : List Nat) : Bool :=
  decide (∀ a : Coordinates xs k → Bool,
    closeTest w xs ok a = true → readModels xs ok a = true)

theorem finiteWidth_spec (k w : Nat) (ok : PhaseCode k) (xs : List Nat) :
    finiteWidth k w ok xs = true ↔
      WidthRepresentable w (Models (fun i : Fin xs.length => xs[i]) (fun t p v => ok t p v = true)) := by
  have check : finiteWidth k w ok xs = true ↔
      ∀ a : Coordinates xs k → Bool, closeTest w xs ok a = true → readModels xs ok a = true :=
    decide_eq_true_iff
  unfold WidthRepresentable
  rw [check,exact_width_iff_closed]
  simp only [closeTest_spec,readModels_spec]

private def kernelFits (bound : Nat) (xs : List Nat) : Bool :=
  decide (xs.length ≤ bound * 4) && xs.all (fun t => decide (t < bound))

private theorem kernelFits_spec (bound : Nat) (xs : List Nat) :
    kernelFits bound xs = true ↔ xs ∈ ConsequenceClosure.shortWords (List.range bound) (bound * 4) := by
  rw [ConsequenceClosure.mem_shortWords]
  simp only [kernelFits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact and_congr_right fun _ =>
    ⟨fun h _ ht => List.mem_range.mpr (h _ ht),fun h _ ht => List.mem_range.mp (h ht)⟩

def recognizes (k w bound : Nat) (ok : PhaseCode k) (xs : List Nat) : Bool :=
  let nucleus := clipTypes 4 xs
  if kernelFits bound nucleus then finiteWidth k w ok nucleus else false

private theorem clip_subset {T : Type} [DecidableEq T] (limit : Nat) (xs : List T) :
    clipTypes limit xs ⊆ xs := by
  intro t seen
  obtain ⟨v,_,h⟩ := List.mem_flatMap.mp seen
  exact (List.mem_filter.mp (List.take_subset _ _ h)).1

private theorem clipFits (bound : Nat) (xs : List Nat) (legal : ∀ t ∈ xs, t < bound) :
    kernelFits bound (clipTypes 4 xs) = true := by
  apply (kernelFits_spec ..).mpr
  apply ConsequenceClosure.mem_shortWords.mpr
  have counted : xs.dedup.toFinset ⊆ Finset.range bound := fun t ht =>
    Finset.mem_range.mpr (legal t (List.mem_dedup.mp (List.mem_toFinset.mp ht)))
  have size : xs.dedup.length ≤ bound := by
    have h := Finset.card_le_card counted
    rwa [List.toFinset_card_of_nodup (List.nodup_dedup _),Finset.card_range] at h
  exact ⟨(clipTypes_size xs 4).trans (Nat.mul_le_mul_right _ size),
    fun t ht => List.mem_range.mpr (legal t (clip_subset _ _ ht))⟩

theorem recognizes_spec (k w bound : Nat) (ok : PhaseCode k) (xs : List Nat)
    (legal : ∀ t ∈ xs, t < bound) :
    recognizes k w bound ok xs = true ↔
      WidthRepresentable w (Models (fun i : Fin xs.length => xs[i]) (fun t p v => ok t p v = true)) := by
  rw [recognizes,ite_eq_left (clipFits bound xs legal),finiteWidth_spec]
  exact (clipTypes_exact_phase xs (fun t p v => ok t p v = true) w).symm

private def acceptedKernels (k w bound : Nat) (ok : PhaseCode k) : List (List Nat) :=
  (ConsequenceClosure.shortWords (List.range bound) (bound * 4)).filter (finiteWidth k w ok)

theorem recognizes_poly (k w bound : Nat) (ok : PhaseCode k) :
    ComputableInPolyTime (recognizes k w bound ok) (encList encNat) encBool := by
  have test := contains (const (acceptedKernels k w bound ok)) (clipTypes_poly 4)
  apply test.of_enc_eq
  intro xs
  apply congrArg encBool
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,acceptedKernels,List.mem_filter,← kernelFits_spec]
  by_cases fits : kernelFits bound (clipTypes 4 xs) = true <;> simp [recognizes,fits]

end CanonicalResidual.PhaseProfiles

#print axioms CanonicalResidual.PhaseProfiles.recognizes_spec
#print axioms CanonicalResidual.PhaseProfiles.recognizes_poly
