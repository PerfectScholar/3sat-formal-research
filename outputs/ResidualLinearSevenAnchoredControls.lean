import ResidualLinearSevenAnchoredLearning
import ResidualLinearSevenBinaryControls

namespace CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Anchors.Controls

open Cslib.Logic.PL DistinctSupports

set_option maxRecDepth 18000
set_option maxHeartbeats 8400000

abbrev anchor := LinearPivotUnitBinary.Controls.anchor
abbrev small := LinearPivotUnitBinary.Controls.fixture

theorem sign_pair (flipped : Bool) :
    ([(0,true),(1,true)] : Row) ∈ learned (small flipped) ↔ flipped = false := by
  cases flipped <;> decide +kernel

def rename (v : Nat) : Nat := if v = 1 then 2 else if v = 2 then 1 else if 3 ≤ v then v + 4 else v

def merged : CNF Nat :=
  small false ++ CNF.relabel rename (small false).tail

theorem merged_linear : HornPair.LinearThree merged := by
  have shape : merged.all (fun r => decide (r.length = 3 ∧ (support r).card = 3)) = true := by decide +kernel
  have meets : merged.all (fun r => merged.all (fun t =>
      decide (r = t ∨ ((support r) ∩ support t).card ≤ 1))) = true := by decide +kernel
  exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp shape r hr),fun r hr s hs distinct =>
    (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp meets r hr) s hs)).resolve_left distinct⟩

theorem merged_has_model : merged.Satisfiable :=
  ⟨fun v => v == 0,by decide +kernel⟩

theorem captures_both_at_anchor :
    [(0,true),(1,true)] ∈ anchorRows (merged,anchor) ∧
    [(0,true),(2,true)] ∈ anchorRows (merged,anchor) := by decide +kernel

theorem captures_both_in_formula :
    [(0,true),(1,true)] ∈ learned merged ∧ [(0,true),(2,true)] ∈ learned merged := by
  have inF : anchor ∈ merged := by decide +kernel
  exact ⟨List.mem_flatMap.mpr ⟨anchor,inF,captures_both_at_anchor.1⟩,
    List.mem_flatMap.mpr ⟨anchor,inF,captures_both_at_anchor.2⟩⟩

theorem single_row_sweep_omits_one_at_anchor :
    LinearPivotUnitBinary.shorten merged anchor = [(0,true),(2,true)] := by decide +kernel

theorem eight_row_separation :
    (¬ ∃ q ∈ learned (SevenBinary.Controls.fixture false), q.Perm [(0,true),(1,true)]) ∧
    SevenProbe.refutes (SevenBinary.Controls.fixture false,twoPins 0 1 false false) = true := by
  refine ⟨?_,SevenBinary.Controls.one_wide_separates false⟩
  intro listed
  have yes := (learned_pair_iff (SevenBinary.Controls.fixtures_linear false) (by decide : (0 : Nat) ≠ 1)
    false false).mp listed
  exact Bool.false_ne_true ((SevenBinary.Controls.binary_misses_both false).symm.trans yes)

end CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Anchors.Controls
