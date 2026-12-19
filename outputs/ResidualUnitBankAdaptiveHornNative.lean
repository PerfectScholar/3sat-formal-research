import ResidualUnitBankAdaptiveHorn

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Barrier (UnitShape encBanks)
open BinaryTorsoPath.Mixed (orElse_poly meet_poly)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components (pieces pieces_poly)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev Q := encPair C N
private abbrev R := BatchBinary.encRow
private abbrev PairAnswers := encPair O O

set_option maxHeartbeats 1150000

theorem narrow_poly : ComputableInPolyTime narrow C B := by
  have short : ComputableInPolyTime (fun r : Clause Nat => decide (r.length ≤ 2)) R B :=
    unary_le' (length_list BatchBinary.encLit) (const 2)
  exact allWithInput id' (short.comp (snd C R))

theorem leaf_poly : ComputableInPolyTime leaf C O :=
  narrow_poly.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) hornEither_poly

private theorem join_poly : ComputableInPolyTime join PairAnswers O := by
  let S := encPair PairAnswers B
  have merge := bool_or.comp ((fst S B).snd'.prod (snd S B))
  have mapped := optionMapWithInput (f := fun (p : (Option Bool × Option Bool) × Bool) c => p.2 || c)
    (fst PairAnswers B).snd' merge
  apply (optionElimWithInput
    (body := fun (p : Option Bool × Option Bool) b => p.2.map fun c => b || c) (fst O O) (const none) mapped
    ).of_enc_eq
  rintro ⟨a,c⟩
  cases a <;> rfl

theorem check_poly (d : Nat) : ComputableInPolyTime (check d) C O := by
  induction d with
  | zero => exact leaf_poly.comp Probe.unit_poly
  | succ d ih =>
    have tryVar : ComputableInPolyTime (fun p : CNF Nat × Nat =>
        join (check d (p.1.restrict p.2 false),check d (p.1.restrict p.2 true))) Q O :=
      join_poly.comp ((ih.comp (Probe.restrictAt_poly false)).prod (ih.comp (Probe.restrictAt_poly true)))
    have pick := findSome_poly (encC := C) (encO := B)
      (offer := fun g v => join (check d (g.restrict v false),check d (g.restrict v true)))
      (CNF.computableInPolyTime_distinctVars N) tryVar
    exact (orElse_poly leaf_poly pick).comp Probe.unit_poly

theorem components_poly (d : Nat) : ComputableInPolyTime (components d) C O := by
  have answers : ComputableInPolyTime (localAnswers d) C (encList O) :=
    (map ((check_poly d).comp (snd (encList N) C))).comp pieces_poly
  exact Probe.emptyRow_poly.ite (const (some false)) (meet_poly.comp answers)

theorem whole_poly (d : Nat) : ComputableInPolyTime (whole d) C O :=
  orElse_poly leaf_poly ((components_poly d).comp Probe.unit_poly)

theorem solve_poly (d : Nat) : ComputableInPolyTime (solve d) encBanks O := by
  have obstruction := (whole_poly d).comp fastObstruction_poly
  have flip := optionMapWithInput (f := fun (_ : Banks) b => !b) obstruction
    (bool_not.comp (snd encBanks B))
  exact fits_poly.ite flip (const none)

theorem P_eq_NP_of_fixed_local_depth (d : Nat)
    (covered : ∀ fs,UnitShape fs → ∀ p ∈ pieces (fastObstruction fs).unitPropagate,Covered d p.2)
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply Barrier.P_eq_NP_of_unit_recognizer (fun fs => (solve d fs).getD false)
    (optionGetDWithInput (solve_poly d) (const false)) _ enc
  intro fs hs
  obtain ⟨b,out⟩ := whole_total (covered fs hs)
  have definite : solve d fs = some (!b) := by simp [solve,(fits_iff fs).mpr hs,out]
  simpa [definite] using (solve_exact definite).2

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive
