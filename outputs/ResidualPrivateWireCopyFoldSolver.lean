
import ResidualPrivateWireCopyQuotient

namespace CanonicalResidual.PrivateWireContraction.CopyFold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChainMatching.Resource.PrivateTickets
open Image (projectedHard projectedHard_poly projectedHard_exact)

set_option maxHeartbeats 950000
attribute [local irreducible] ComputableInPolyTime projectedHard fold

def attempt (f : CNF Nat) : Option Bool :=
  (MixedOrientation.readCNF f).elim none
    (fun g => MixedOrientation.finish (HornPair.clean (fold (prepare (MixedOrientation.compressed g)))))

private theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases read : MixedOrientation.readCNF f with
  | none => simp [attempt,read] at hit
  | some g =>
    have ready : MixedOrientation.finish (HornPair.clean (fold (prepare (MixedOrientation.normalized f)))) = some b := by
      simpa [attempt,MixedOrientation.normalized,read] using hit
    have clean : (HornPair.clean (fold (prepare (MixedOrientation.normalized f)))).Satisfiable ↔
        (fold (prepare (MixedOrientation.normalized f))).Satisfiable :=
      exists_congr (fun a => by rw [HornPair.clean_eval])
    exact (MixedOrientation.finish_exact ready).trans
      (clean.trans ((fold_sat _).trans ((prepare_sat _).trans (MixedOrientation.normalized_exact read))))

private theorem attempt_poly : ComputableInPolyTime attempt encCNF (encOption encBool) :=
  optionElimWithInput (body := fun (_ : CNF Nat) g =>
    MixedOrientation.finish (HornPair.clean (fold (prepare (MixedOrientation.compressed g)))))
    MixedOrientation.readCNF_poly (const none)
    ((MixedOrientation.finish_poly.comp
      (HornPair.clean_poly.comp (fold_poly.comp (prepare_poly.comp MixedOrientation.compressed_poly)))).comp
        (snd encCNF encCNF))

def solve (f : CNF Nat) : Option Bool :=
  (PrivateWireContraction.solve f).orElse (fun _ => attempt f)

theorem solve_retains {f : CNF Nat} {b : Bool} (old : PrivateWireContraction.solve f = some b) :
    solve f = some b := by simp [solve,old]

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases old : PrivateWireContraction.solve f with
  | none => exact attempt_exact (by simpa [solve,old] using hit)
  | some a => exact PrivateWireContraction.solve_exact (by simpa [solve,old] using hit)

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption encBool) := by
  let run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    PrivateWireContraction.solve_poly attempt_poly ((optionSome encBool).comp (snd encCNF encBool))
  exact run.of_enc_eq (fun f => by cases old : PrivateWireContraction.solve f <;> simp [solve,old])

def foldedHard (f : CNF Nat) : CNF Nat := fold (projectedHard f)

def FoldedImage (g : CNF Nat) : Prop := ∃ f : CNF Nat, g = foldedHard f

private theorem foldedHard_poly : ComputableInPolyTime foldedHard encCNF encCNF :=
  fold_poly.comp projectedHard_poly

private theorem foldedHard_exact (f : CNF Nat) : (foldedHard f).Satisfiable ↔ f ∈ ThreeSAT :=
  (fold_sat _).trans (projectedHard_exact f)

theorem folded_image_hard : NPHard encCNF {g : CNF Nat | FoldedImage g ∧ g.Satisfiable} := by
  apply ThreeSAT_npHard.trans
  refine ⟨foldedHard,foldedHard_poly,fun f => ?_⟩
  change f ∈ ThreeSAT ↔ FoldedImage (foldedHard f) ∧ (foldedHard f).Satisfiable
  rw [and_iff_right (show FoldedImage (foldedHard f) from ⟨f,rfl⟩)]
  exact (foldedHard_exact f).symm

theorem P_eq_NP_of_folded_decider (decideCore : CNF Nat → Bool)
    (time : ComputableInPolyTime decideCore encCNF encBool)
    (correct : ∀ f, FoldedImage f → (decideCore f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨decideCore ∘ foldedHard,time.comp foldedHard_poly,fun f => ?_⟩
  exact ((correct _ ⟨f,rfl⟩).trans (foldedHard_exact f)).symm

#print axioms solve_retains
#print axioms solve_exact
#print axioms solve_poly
#print axioms folded_image_hard
#print axioms P_eq_NP_of_folded_decider

end CanonicalResidual.PrivateWireContraction.CopyFold
