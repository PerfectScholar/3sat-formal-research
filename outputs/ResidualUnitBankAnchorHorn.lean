import ResidualUnitBankAnchorHullNative
import ResidualHornOrientationNative
import ResidualSemanticSupportBinaryQuotientNative
import ResidualBinaryTorsoPathActual

namespace CanonicalResidual.BinaryBankHull.UnitAnchor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Barrier (UnitShape Representable encBanks)
open PhaseJoin.Cofactor.HornBlock
open SemanticSupport

set_option maxHeartbeats 790000

def hornEither (f : CNF Nat) : Option Bool :=
  (Orientation.decideHorn f).orElse fun _ => Orientation.decideHorn (BinaryQuotient.prepare f)

theorem hornEither_exact {f : CNF Nat} {b : Bool} (found : hornEither f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : Orientation.decideHorn f with
  | none =>
    have next : Orientation.decideHorn (BinaryQuotient.prepare f) = some b := by
      simpa [hornEither,h] using found
    exact ((Orientation.decideHorn_spec _ _).mp next).2.trans (BinaryQuotient.prepare_sat f)
  | some result =>
    have same : result = b := by simpa [hornEither,h] using found
    exact same ▸ ((Orientation.decideHorn_spec _ _).mp h).2

private theorem horn_available {f : CNF Nat} (h : Orientation.Renamable f) :
    ∃ b,Orientation.decideHorn f = some b := by
  classical
  exact ⟨decide f.Satisfiable,(Orientation.decideHorn_spec _ _).mpr ⟨h,by simp⟩⟩

theorem hornEither_total (f : CNF Nat) :
    (hornEither f).isSome = true ↔
      Orientation.Renamable f ∨ Orientation.Renamable (BinaryQuotient.prepare f) := by
  constructor
  · intro found
    cases h : Orientation.decideHorn f with
    | some b => exact Or.inl ((Orientation.decideHorn_spec f b).mp h).1
    | none =>
      have next : (Orientation.decideHorn (BinaryQuotient.prepare f)).isSome = true := by
        simpa [hornEither,h] using found
      cases hx : Orientation.decideHorn (BinaryQuotient.prepare f) with
      | none => simp [hx] at next
      | some b => exact Or.inr ((Orientation.decideHorn_spec _ b).mp hx).1
  · rintro (raw | after)
    · obtain ⟨b,h⟩ := horn_available raw
      simp [hornEither,h]
    · obtain ⟨b,h⟩ := horn_available after
      cases raw : Orientation.decideHorn f <;> simp [hornEither,raw,h]

def solve (fs : Banks) : Option Bool :=
  if fits fs then (hornEither (fastObstruction fs)).map (fun b => !b) else none

theorem solve_exact {fs : Banks} {b : Bool} (found : solve fs = some b) :
    UnitShape fs ∧ (b = true ↔ Representable fs) := by
  unfold solve at found
  split at found
  · rename_i ready
    have shape := (fits_iff fs).mp ready
    obtain ⟨value,answer,rfl⟩ := Option.map_eq_some_iff.mp found
    have after : (fastObstruction fs).Satisfiable ↔ (Barrier.obstruction fs).Satisfiable :=
      exists_congr (fun a => by rw [fastObstruction_eval shape a])
    have wide : ∀ g ∈ fs,∀ r ∈ g,r.length ≤ 2 := fun g hg r hr => by rw [(shape g hg).2.1 r hr]; decide
    have decideFor := (hornEither_exact answer).trans (after.trans ((Barrier.obstruction_exact shape).trans
      (not_congr (Barrier.reverse_iff_representable wide))))
    have flip : (!value = true) ↔ ¬ (value = true) := by cases value <;> simp
    exact ⟨shape,flip.trans ((not_congr decideFor).trans not_not)⟩
  · simp at found

theorem solve_coverage (fs : Banks) :
    (solve fs).isSome = true ↔ UnitShape fs ∧
      (Orientation.Renamable (fastObstruction fs) ∨ Orientation.Renamable (BinaryQuotient.prepare (fastObstruction fs))) := by
  cases h : fits fs
  · have no : ¬ UnitShape fs := fun shape => Bool.false_ne_true (h.symm.trans ((fits_iff fs).mpr shape))
    simp [solve,h,no]
  · have yes := (fits_iff fs).mp h
    simp [solve,h,yes,hornEither_total]

theorem hornEither_poly : ComputableInPolyTime hornEither encCNF (encOption encBool) :=
  BinaryTorsoPath.Mixed.orElse_poly Orientation.decideHorn_poly
    (Orientation.decideHorn_poly.comp BinaryQuotient.prepare_poly)

theorem solve_poly : ComputableInPolyTime solve encBanks (encOption encBool) := by
  have source := hornEither_poly.comp fastObstruction_poly
  have answer := optionMapWithInput (f := fun (_ : Banks) b => !b) source
    (bool_not.comp (snd encBanks encBool))
  exact fits_poly.ite answer (const none)

theorem P_eq_NP_of_full_orientation
    (covered : ∀ fs, UnitShape fs → Orientation.Renamable (fastObstruction fs) ∨
      Orientation.Renamable (BinaryQuotient.prepare (fastObstruction fs)))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply Barrier.P_eq_NP_of_unit_recognizer (fun fs => (solve fs).getD false)
    (optionGetDWithInput solve_poly (const false)) _ enc
  intro fs hs
  have ready := (solve_coverage fs).mpr ⟨hs,covered fs hs⟩
  cases found : solve fs with
  | none => simp [found] at ready
  | some b => simpa only [found,Option.getD_some] using (solve_exact found).2

end CanonicalResidual.BinaryBankHull.UnitAnchor
