import ResidualSignedChoiceHallGirth

/-! A sharp five-sign obstruction can remove an original model and retain another. -/
namespace CanonicalResidual.SignedChoice.HallCuts

open Cslib.Logic.PL

def sharpTable : CNF Nat :=
  [[(0,false),(1,true),(2,true)],[(3,true),(4,false),(5,false)],[(6,true),(7,false),(8,false)],
   [(0,true),(3,false),(6,true)],[(1,true),(4,true),(7,true)],[(2,false),(5,true),(8,false)],
   [(0,true),(4,false),(8,true)],[(1,false),(5,true),(6,false)],[(2,false),(3,true),(7,false)],
   [(0,false),(5,false),(7,true)],[(1,false),(3,false),(8,true)],[(2,true),(4,true),(6,false)]]

def fiveSigns : Pins := [(0,false),(1,true),(2,true),(4,true),(7,true)]

def lostModel (v : Nat) : Bool := v != 0

theorem sharp_linear : HornPair.LinearThree sharpTable := by
  unfold HornPair.LinearThree
  decide +kernel

theorem sharp_distinct : sharpTable.Nodup := by decide +kernel

theorem sharp_both_twice (v : Nat) (live : v ∈ sharpTable.distinctVars) (b : Bool) :
    AutarkyProfile.occurrences sharpTable (v,b) = 2 := by
  have outside : sharpTable.distinctVars.all (fun u => decide (u < 9)) = true := by decide +kernel
  have counts : (List.range 9).all (fun u => (AutarkyProfile.occurrences sharpTable (u,false) == 2) &&
      (AutarkyProfile.occurrences sharpTable (u,true) == 2)) = true := by decide +kernel
  have bound := of_decide_eq_true (List.all_eq_true.mp outside v live)
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp counts v (List.mem_range.mpr bound))
  cases b
  · exact beq_iff_eq.mp both.1
  · exact beq_iff_eq.mp both.2

theorem sharp_fixed : TwoTerminal.SignedIncidence.inside sharpTable = [] := by decide +kernel

theorem five_rows_exact : neighborhood (allPositions sharpTable) fiveSigns = [0,4,9,11] := by decide +kernel

theorem five_is_deficient : deficient (allPositions sharpTable) fiveSigns = true := by decide +kernel

theorem sharp_cut_emitted : denial fiveSigns ∈ cuts 5 (allPositions sharpTable) := by
  have every : fiveSigns.all (fun l => (alphabet sharpTable).contains l) = true := by decide +kernel
  have inside : fiveSigns ⊆ alphabet sharpTable :=
    fun l live => List.contains_iff_mem.mp (List.all_eq_true.mp every l live)
  exact cuts_exact.mpr ⟨fiveSigns,plans_complete inside (by decide +kernel) (by decide +kernel),five_is_deficient,rfl⟩

theorem sharp_loses_model : sharpTable.eval lostModel = true ∧
    (augment 5 (allPositions sharpTable)).eval lostModel = false := by
  refine ⟨by decide +kernel,?_⟩
  apply Bool.eq_false_iff.mpr
  intro solved
  have there : denial fiveSigns ∈ augment 5 (allPositions sharpTable) := List.mem_append_right _ sharp_cut_emitted
  have check := (CNF.eval_eq_true_iff ..).mp solved _ there
  have falseVal : (denial fiveSigns).eval lostModel = false := by decide +kernel
  rw [falseVal] at check
  exact Bool.noConfusion check

theorem sharp_preserves_sat : (augment 5 (allPositions sharpTable)).Satisfiable := by
  obtain ⟨m,all,maximal⟩ := matching_uses_all
    (fun r hr => (sharp_linear.1 r hr).1.le) (fun v live b => (sharp_both_twice v live b).ge)
  exact (global_augment_exact maximal all 5).mpr ⟨lostModel,sharp_loses_model.1⟩

theorem sharp_minimum : (∀ cap ≤ 4, cuts cap (allPositions sharpTable) = []) ∧
    denial fiveSigns ∈ cuts 5 (allPositions sharpTable) :=
  ⟨fun _ h => no_small_full_cut sharp_linear sharp_distinct
    (fun v live b => (sharp_both_twice v live b).ge) h,sharp_cut_emitted⟩

end CanonicalResidual.SignedChoice.HallCuts
