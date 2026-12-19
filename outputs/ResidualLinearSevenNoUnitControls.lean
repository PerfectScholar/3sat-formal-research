import ResidualLinearSevenNoUnit

namespace CanonicalResidual.LinearTwoPinMinimum.SevenDiagrams.Controls

open Cslib.Logic.PL DistinctSupports

set_option maxRecDepth 13000
set_option maxHeartbeats 4800000

def cycle (x : Nat) : CNF Nat :=
  [[(0,true),(x,true),(x+1,true)],[(1,true),(x+1,false),(x+2,true)],
    [(0,true),(x+2,false),(x+3,true)],[(1,true),(x+3,false),(x,true)]]

def fixture (flipped : Bool) : CNF Nat := cycle 2 ++ cycle 6 ++ cycle 10 ++ [[(2,flipped),(6,false),(10,false)]]

private def shapeCheck (f : CNF Nat) : Bool :=
  (f.all fun r => decide (r.length = 3 ∧ (support r).card = 3)) &&
  (f.all fun r => f.all fun s => decide (r = s ∨ ((support r) ∩ (support s)).card ≤ 1))

theorem fixtures_linear (flipped : Bool) : HornPair.LinearThree (fixture flipped) := by
  have checked : shapeCheck (fixture flipped) = true := by cases flipped <;> decide +kernel
  obtain ⟨widths,overlap⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp widths r hr),fun r hr s hs apart =>
    (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp overlap r hr) s hs)).resolve_left apart⟩

theorem same_unsigned : (fixture true).map (List.map Prod.fst) = (fixture false).map (List.map Prod.fst) := rfl

theorem no_units (flipped : Bool) : hasUnit (fixture flipped,twoPins 0 1 false false) = false := by
  cases flipped <;> decide +kernel

private theorem cycle_forces {x : Nat} {a : Nat → Bool} (p : a 0 = false) (q : a 1 = false)
    (yes : (cycle x).eval a = true) : a x = true := by
  cases v0 : a x <;> cases v1 : a (x+1) <;> cases v2 : a (x+2) <;> cases v3 : a (x+3) <;>
    simp_all [cycle,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem original_has_model : (fixture false).Satisfiable :=
  ⟨fun v => decide (v < 2),by decide +kernel⟩

theorem original_entails (a : Nat → Bool) (model : (fixture false).eval a = true) : a 0 = true ∨ a 1 = true := by
  by_contra off
  push Not at off
  have first : a 0 = false := Bool.eq_false_iff.mpr off.1
  have second : a 1 = false := Bool.eq_false_iff.mpr off.2
  have all := (CNF.eval_eq_true_iff ..).mp model
  have h2 := cycle_forces (x := 2) first second ((CNF.eval_eq_true_iff ..).mpr
    (fun r hr => all r (by simp [fixture,hr])))
  have h6 := cycle_forces (x := 6) first second ((CNF.eval_eq_true_iff ..).mpr
    (fun r hr => all r (by simp [fixture,hr])))
  have h10 := cycle_forces (x := 10) first second ((CNF.eval_eq_true_iff ..).mpr
    (fun r hr => all r (by simp [fixture,hr])))
  have last : Clause.eval a [(2,false),(6,false),(10,false)] = true :=
    all _ (by simp [fixture])
  simp [Clause.eval_cons,Literal.eval,h2,h6,h10] at last

theorem flipped_model_under_pins : ∃ a : Nat → Bool, (fixture true).eval a = true ∧ a 0 = false ∧ a 1 = false :=
  ⟨fun v => decide (2 ≤ v),by decide +kernel⟩

theorem thirteen_rows : (fixture false).length = 13 := rfl

theorem all_seven_subsets_open {g : CNF Nat} (small : g ⊆ fixture false) (few : g.length ≤ 7) :
    (g.restrictList (twoPins 0 1 false false)).Satisfiable :=
  skip_seven_sources (fixtures_linear false) small few 0 1 false false (no_units false)

end CanonicalResidual.LinearTwoPinMinimum.SevenDiagrams.Controls
