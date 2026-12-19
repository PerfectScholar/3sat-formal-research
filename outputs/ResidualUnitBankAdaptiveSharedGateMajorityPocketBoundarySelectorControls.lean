import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundarySelector
import ResidualUnitBankAdaptiveSharedGateMajorityPocketSparseClosureControls

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundarySelector.Controls

open Cslib.Logic.PL Cslib.Complexity
open SparseClosure.Controls (wider boundary)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

def twoPairs : CNF Nat :=
  [[(0,false),(4,true)],[(1,false),(4,true)],[(2,false),(4,false)],[(3,false),(4,false)]]

def threeAndOne : CNF Nat :=
  [[(0,false),(4,true)],[(1,false),(4,true)],[(2,false),(4,false)],[(3,false),(4,true)]]

def ports : List Nat := [0,1,2,3,4]

theorem same_width_four_projection :
    SparseClosure.close (ports,twoPairs ++ wider) = twoPairs ++ [boundary] ∧
      SparseClosure.close (ports,threeAndOne ++ wider) = threeAndOne ++ [boundary] := by decide +kernel

theorem original_clause_minimum_is_four : (BinaryClauseMinimum.trim (build twoPairs) boundary).length = 4 := by
  decide +kernel

theorem no_single_ternary_replacement (s : Clause Nat) (same : BinaryClauseMinimum.Relative twoPairs boundary s) :
    4 ≤ s.length := by
  have thin : ∀ r ∈ twoPairs,r.length ≤ 2 := by decide +kernel
  have canFail : BinaryClauseMinimum.Falsifiable twoPairs boundary :=
    (BinaryClauseMinimum.falsifiable_iff ..).mpr ⟨fun _ => false,by decide +kernel,by decide +kernel⟩
  simpa only [original_clause_minimum_is_four] using BinaryClauseMinimum.trim_minimum thin canFail same

theorem selector_rebuilds_two_ternary_rows :
    splice (prepare twoPairs 4,boundary) = [[(4,true),(2,true),(3,true)],[(4,false),(0,true),(1,true)]] := by
  decide +kernel

theorem repaired_formula_is_ternary : NAE.SharedSelectors.widthCheck
    (rewrite (SparseClosure.close (ports,twoPairs ++ wider))) = true := by decide +kernel

theorem changed_sign_misses_all_selectors : (pick (views (threeAndOne ++ [boundary]),boundary)).isNone = true := by
  decide +kernel

theorem changed_sign_keeps_width_four : rewrite (SparseClosure.close (ports,threeAndOne ++ wider)) =
    threeAndOne ++ [boundary] := by decide +kernel

private def excluded (v : Nat) : Bool := v == 4

private def admitted (i : Fin 4) (v : Nat) : Bool :=
  if i.val = 3 then v == 2 else v == 4 || v == (if i.val = 2 then 3 else i.val)

private theorem disjoint_changes (i j : Fin 4) (v : Nat) (different : i ≠ j)
    (changed : admitted i v ≠ excluded v) : admitted j v = excluded v := by
  by_cases nearby : v < 5
  · interval_cases v <;> revert i j <;> decide +kernel
  · have h₀ : v ≠ 0 := by omega
    have h₁ : v ≠ 1 := by omega
    have h₂ : v ≠ 2 := by omega
    have h₃ : v ≠ 3 := by omega
    have h₄ : v ≠ 4 := by omega
    fin_cases i <;> simp [admitted,excluded,h₀,h₁,h₂,h₃,h₄] at changed

theorem changed_sign_requires_width_four (g : CNF Nat)
    (exact_ : ∀ a : Nat → Bool,g.eval a = (threeAndOne ++ [boundary]).eval a) :
    ∃ r ∈ g,4 ≤ r.length := by
  classical
  have no : ¬ g.eval excluded = true := by rw [exact_]; decide +kernel
  simp only [CNF.eval_eq_true_iff,not_forall] at no
  obtain ⟨r,used,miss⟩ := no
  have test (i : Fin 4) : (threeAndOne ++ [boundary]).eval (admitted i) = true := by
    revert i
    decide +kernel
  have witness (i : Fin 4) : ∃ l ∈ r,admitted i l.1 = l.2 :=
    (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp ((exact_ (admitted i)).trans (test i)) r used)
  let choose (i : Fin 4) : ↥r.toFinset := ⟨(witness i).choose,List.mem_toFinset.mpr (witness i).choose_spec.1⟩
  have off (i : Fin 4) : admitted i (choose i).val.1 ≠ excluded (choose i).val.1 := by
    intro same
    exact miss ((Clause.eval_eq_true_iff ..).mpr ⟨_,(witness i).choose_spec.1,same.symm.trans (witness i).choose_spec.2⟩)
  have distinct : Function.Injective choose := by
    intro i j same
    by_contra offIndex
    have names := congrArg (fun x : ↥r.toFinset => x.val.1) same
    apply off j
    rw [← names]
    exact disjoint_changes i j _ offIndex (off i)
  refine ⟨r,used,?_⟩
  have cap := Fintype.card_le_of_injective choose distinct
  simp only [Fintype.card_fin,Fintype.card_coe] at cap
  exact cap.trans (List.toFinset_card_le r)

theorem real_entry_decides_repaired : run (ports,twoPairs ++ wider) = some true := by decide +kernel

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundarySelector.Controls
