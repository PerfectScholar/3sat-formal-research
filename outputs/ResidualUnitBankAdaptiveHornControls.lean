import ResidualUnitBankAdaptiveHornNative
import ResidualUnitBankAnchorHornControls

/-! Direct controls for branch-dependent signs and independent split budgets. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.Controls

open Cslib.Logic.PL
open Barrier (build UnitShape)
open PhaseJoin.Cofactor.HornBlock
open SemanticSupport
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components (pieces)

set_option maxHeartbeats 1100000

private def switch (x y z u v : Nat) : CNF Nat :=
  [[(x,true),(y,true),(z,true)],[(x,true),(y,true),(z,false)],
   [(x,false),(y,false),(z,true)],[(x,false),(y,false),(z,false)],[(y,true),(u,true),(v,true)]]

private def first := switch 0 1 2 3 4
private def second := switch 5 6 7 8 9
private def shifted := switch 3 4 5 6 7

private def half (b : Bool) : CNF Nat := first.restrict 0 b

theorem separate_horn_masks :
    narrow (half false) = false ∧ narrow (half true) = false ∧
    Orientation.Renamable (half false) ∧ Orientation.Renamable (half true) := by
  exact ⟨rfl,rfl,
    (Orientation.solve_checks _).mp (by decide +kernel),
    (Orientation.solve_checks _).mp (by decide +kernel)⟩

theorem no_common_mask :
    ¬ ∃ mask : Nat → Bool, (PolarityChange.formula mask (half false)).IsHorn ∧
      (PolarityChange.formula mask (half true)).IsHorn := by
  rintro ⟨mask,l,r⟩
  have lrows := (CNF.eval_eq_true_iff ..).mp ((Orientation.checks_exact mask _).mpr l)
  have rrows := (CNF.eval_eq_true_iff ..).mp ((Orientation.checks_exact mask _).mpr r)
  have a := lrows [(1,true),(2,true)] (by decide +kernel)
  have b := lrows [(1,true),(2,false)] (by decide +kernel)
  have c := rrows [(1,false),(2,true)] (by decide +kernel)
  have d := rrows [(1,false),(2,false)] (by decide +kernel)
  cases hy : mask 1 <;> cases hz : mask 2 <;>
    simp_all [Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem first_covered : Covered 1 first := by
  refine Or.inr ⟨0,by decide +kernel,?_,?_⟩
  · change Leaf (half false)
    exact Or.inr (Or.inl separate_horn_masks.2.2.1)
  · change Leaf (half true)
    exact Or.inr (Or.inl separate_horn_masks.2.2.2)

private theorem second_covered : Covered 1 second := by
  refine Or.inr ⟨5,by decide +kernel,?_,?_⟩
  all_goals
    apply Or.inr ∘ Or.inl
    apply (Orientation.solve_checks _).mp
    decide +kernel

private theorem shifted_covered : Covered 1 shifted := by
  refine Or.inr ⟨3,by decide +kernel,?_,?_⟩
  all_goals
    apply Or.inr ∘ Or.inl
    apply (Orientation.solve_checks _).mp
    decide +kernel

private theorem raw_first_open : leaf first = none := by
  decide +kernel

private theorem raw_second_open : leaf second = none := by
  decide +kernel

private theorem two_pieces : ((pieces ((first ++ second).unitPropagate)).map Prod.snd).Perm
    [first,second] := by
  decide +kernel

theorem two_independent_budgets :
    check 0 first = none ∧ check 0 second = none ∧ whole 1 (first ++ second) = some true := by
  have found : ∃ b,whole 1 (first ++ second) = some b := by
    apply whole_total
    intro p hp
    have hp := two_pieces.subset (List.mem_map_of_mem hp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with eq | eq
    · exact eq ▸ first_covered
    · exact eq ▸ second_covered
  have sat : (first ++ second).Satisfiable :=
    ⟨fun n => (n != 1) && (n != 6),by decide +kernel⟩
  obtain ⟨b,out⟩ := found
  have value := (whole_exact out).mpr sat
  exact ⟨raw_first_open,raw_second_open,value ▸ out⟩

private def raw : CNF Nat := [[(0,false)],[(1,false)],[(2,false)]] ++ shifted

private theorem first_shape : UnitShape (build first) := (fits_iff _).mp (by decide +kernel)

private theorem raw_formula : fastObstruction (build first) = raw := by
  rw [UnitAnchor.Controls.obstruction_on_build first_shape]
  rfl

private theorem one_piece : pieces raw.unitPropagate = [([3,4,5,6,7],shifted)] := by
  decide +kernel

private theorem raw_open : hornEither raw = none := by
  decide +kernel

theorem bank_strict_extension : UnitAnchor.solve (build first) = none ∧
    solve 1 (build first) = some false := by
  have ready := (fits_iff _).mpr first_shape
  have old : UnitAnchor.solve (build first) = none := by
    simp [UnitAnchor.solve,ready,raw_formula,raw_open]
  have found : ∃ b,whole 1 raw = some b := by
    apply whole_total
    intro p hp
    rw [one_piece] at hp
    rcases List.mem_singleton.mp hp with rfl
    exact shifted_covered
  obtain ⟨b,out⟩ := found
  have sat : raw.Satisfiable := ⟨fun n => decide (3 ≤ n) && n != 4,by decide +kernel⟩
  have done : whole 1 raw = some true := ((whole_exact out).mpr sat) ▸ out
  exact ⟨old,by simp [solve,ready,raw_formula,done]⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.Controls
