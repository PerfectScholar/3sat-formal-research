import ResidualColourOrientationFeedback

namespace CanonicalResidual.ColourApexFold.OrientationFeedback

open Cslib.Complexity

theorem select_complete {g : Graph} {o : Offer} (used : o ∈ offers g)
    (forced : ∀ bits, (board g).Holds bits → (pathRow (ApexLift.bound g) o.1 o.2).Holds bits) :
    (select g (survey g).2).isSome = true := by
  obtain ⟨i,inside,atOffer⟩ := List.mem_iff_getElem.mp used
  have input : (offers g)[i]? = some o := by rw [List.getElem?_eq_getElem inside,atOffer]
  have query : (batch g).2[i]? = some (pathRow (ApexLift.bound g) o.1 o.2) := by
    simp only [batch,List.getElem?_map,input,Option.map_some]
  have yes : (survey g).2[i]? = some true :=
    (AffineSharedElimination.run_replies (batch g) i).mpr ⟨_,query,forced⟩
  obtain ⟨atAnswer,atTrue⟩ := List.getElem?_eq_some_iff.mp yes
  have cap : i < ((offers g).zip (survey g).2).length := by rw [List.length_zip]; omega
  have member : (o,true) ∈ (offers g).zip (survey g).2 := by
    rw [← atOffer,← atTrue,← List.getElem_zip (h := cap)]
    exact List.getElem_mem _
  unfold select
  cases found : ((offers g).zip (survey g).2).find? Prod.snd with
  | none => exact ((List.find?_eq_none.mp found) (o,true) member rfl).elim
  | some _ => rfl

theorem survivor_exhausts {initial g : Graph} (survived : run initial = some g) :
    (survey g).1 = true ∧ select g (survey g).2 = none := by
  have fixed := run_fixed initial
  rw [survived] at fixed
  change step g = some g at fixed
  dsimp only [step] at fixed
  split at fixed
  · contradiction
  · rename_i notRejected
    have cleared := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr notRejected)
    have consistent : (survey g).1 = true := by
      cases live : (survey g).1 <;> simp [live] at cleared ⊢
    refine ⟨consistent,?_⟩
    cases picked : select g (survey g).2 with
    | none => rfl
    | some o =>
      have eq : replace g o = g := by simpa only [picked,Option.map_some,Option.getD_some,Option.some.injEq] using fixed
      have decreases := (replace_progress (selected_sound picked).1).2.2
      rw [eq] at decreases
      exact (Nat.lt_irrefl _ decreases).elim

theorem surviving_offer_contingent {initial g : Graph} (survived : run initial = some g)
    {o : Offer} (used : o ∈ offers g) :
    ∃ bits, (board g).Holds bits ∧ ¬ (pathRow (ApexLift.bound g) o.1 o.2).Holds bits := by
  classical
  by_contra no
  have forced bits (good : (board g).Holds bits) : (pathRow (ApexLift.bound g) o.1 o.2).Holds bits :=
    Classical.byContradiction fun denied => no ⟨bits,good,denied⟩
  have chosen := select_complete used forced
  simp only [(survivor_exhausts survived).2,Option.isSome_none,Bool.false_eq_true] at chosen

end CanonicalResidual.ColourApexFold.OrientationFeedback
