import ResidualCNFParityEliminationMatchingSignedQuotientCycleResidual
import ResidualCNFParityEliminationMatchingSignedQuotientNative

/-! The verified residual itself still carries a polynomial image of an NP-complete language. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1100000
set_option maxRecDepth 12500
attribute [local irreducible] ComputableInPolyTime

private abbrev normalized (f : CNF Nat) := CanonicalResidual.BinaryBankHull.Barrier.prepare f

private abbrev repeatedSource (f : CNF Nat) := repeatRows (normalized f)

def hardResidual (f : CNF Nat) : CNF Nat :=
  (reduce (boundedImage (repeatedSource f))).getD [[]]

private theorem repeated_shape (f : CNF Nat) : (repeatedSource f).IsExactThreeDistinct := by
  intro c hc
  have was : c ∈ normalized f := (List.mem_append.mp hc).elim id id
  exact CanonicalResidual.BinaryBankHull.Barrier.prepare_shape f c was

private theorem source_width (f : CNF Nat) : WidthThree (repeatedSource f) :=
  fun r hr => (repeated_shape f r hr).1.le

theorem hardResidual_poly : ComputableInPolyTime hardResidual encCNF encCNF := by
  have norm : ComputableInPolyTime CanonicalResidual.BinaryBankHull.Barrier.prepare encCNF encCNF :=
    EUThreeSAT.computableInPolyTime_syntaxCheck.ite id' (const CanonicalResidual.PairEraseSemantic.emptyCube)
  exact optionGetDWithInput (reduce_poly.comp (boundedImage_poly.comp (repeatRows_poly.comp norm)))
    (const ([[]] : CNF Nat))

theorem hardResidual_eq (f : CNF Nat) : hardResidual f = contracted (repeatedSource f) := by
  have accepted : reduce (boundedImage (repeatedSource f)) = some (contracted (repeatedSource f)) :=
    repeated_image_reduces (source_width f) (repeatRows_repeated (normalized f))
  simpa only [hardResidual,Option.getD_some] using congrArg (fun o : Option (CNF Nat) => o.getD [[]]) accepted

theorem hardResidual_shape (f : CNF Nat) : (hardResidual f).IsExactThreeDistinct := by
  rw [hardResidual_eq]
  exact contracted_exact_three (repeated_shape f) (repeatRows_repeated _)

theorem hardResidual_exact (f : CNF Nat) : (hardResidual f).Satisfiable ↔ f ∈ EUThreeSAT := by
  rw [hardResidual_eq,repeated_image_matches_source (source_width f) (repeatRows_repeated _),
    repeatRows_threeSAT]
  have width : WidthThree (normalized f) := fun r hr =>
    (CanonicalResidual.BinaryBankHull.Barrier.prepare_shape f r hr).1.le
  change (WidthThree (normalized f) ∧ (normalized f).Satisfiable) ↔ f ∈ EUThreeSAT
  exact (and_iff_right width).trans
    (CanonicalResidual.BinaryBankHull.Barrier.prepare_sat f)

def ResidualSAT : Set (CNF Nat) := {q | (∃ f, q = hardResidual f) ∧ q.Satisfiable}

theorem residual_npHard : NPHard encCNF ResidualSAT :=
  EUThreeSAT_npComplete.2.trans
    ⟨hardResidual,hardResidual_poly,fun f => ⟨fun yes => ⟨⟨f,rfl⟩,(hardResidual_exact f).mpr yes⟩,
      fun yes => (hardResidual_exact f).mp yes.2⟩⟩

theorem P_eq_NP_if_decides_residuals (solve : CNF Nat → Bool)
    (time : ComputableInPolyTime solve encCNF encBool)
    (sound : ∀ f, solve (hardResidual f) = true ↔ (hardResidual f).Satisfiable)
    {I : Type} (enc : I ↪ List Bool) : Cslib.Complexity.P enc = NP enc := by
  apply EUThreeSAT_npComplete.P_eq_NP_of_mem_P ?_ enc
  exact mem_P.mpr ⟨solve ∘ hardResidual,time.comp hardResidual_poly,
    fun f => ((sound f).trans (hardResidual_exact f)).symm⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient
