import ResidualRetainedMatchingHardness

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn.Matching.Cases

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 6600
set_option maxHeartbeats 1450000

private def extraLeft : Clause Nat := [(0,true),(1,true),(3,true)]
private def extraRight : Clause Nat := [(0,false),(2,true),(3,false)]

def yesTwin : CNF Nat := noSource.drop 1 ++ [extraLeft,extraRight]

def noTwin : CNF Nat := noSource ++ [extraLeft]

theorem twins_same_size :
    yesTwin.length = 9 ∧ noTwin.length = 9 ∧
    (reduce yesTwin).length = 13 ∧ (reduce noTwin).length = 13 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem yesTwin_yes : yesTwin ∈ EUThreeSAT :=
  ⟨(EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel),⟨fun _ => true,by decide +kernel⟩⟩

private theorem noTwin_no : noTwin ∉ EUThreeSAT := by
  rintro ⟨_,a,model⟩
  have split : (noSource.eval a && Clause.eval a extraLeft) = true := by
    simpa [noTwin] using model
  exact noSource_unsat ⟨a,(Bool.and_eq_true_iff.mp split).1⟩

theorem twins_opposite_answers :
    (reduce yesTwin).Satisfiable ∧ ¬ (reduce noTwin).Satisfiable ∧
    run (reduce yesTwin) = none ∧ run (reduce noTwin) = none := by
  exact ⟨(reduce_exact _).mpr yesTwin_yes,fun sat => noTwin_no ((reduce_exact _).mp sat),
    reduction_entirely_undecided _,reduction_entirely_undecided _⟩

theorem source_guard_controls :
    reduce [] = board yesSource ∧
    reduce [[(7,true)]] = board noSource := by
  exact ⟨by decide +kernel,by decide +kernel⟩

#eval
  ((reduce yesTwin).length,(reduce noTwin).length,run (reduce yesTwin),run (reduce noTwin))

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch.Horn.Matching.Cases
