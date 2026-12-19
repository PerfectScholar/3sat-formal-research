import ResidualCoupledPivotRupPrefix
import ResidualPivotRupRestore
import ResidualMonotoneCoupledSupport

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledPivotRupPrefix

open SupportSynthesis (coupledChecker crossingNumbered)
open PivotRup

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def sourceRows : List KernelRup.Row := SupportSynthesis.numbered 5 ++ crossingNumbered 5

def original (id : Nat) : KernelRup.Row :=
  if id < first then (sourceRows[id]?).getD [] else (derivedRows[id - first]?).getD []

private def compact (name : Nat) : Nat := variableNames.toList.idxOf name

private theorem source_count : sourceRows.length = first := by decide +kernel

theorem checked_alignment : checkAlignment compact restore database original first steps = true := by decide +kernel

private theorem known_inputs (a : Nat → Bool) (model : (coupledChecker 5).eval a = true) :
    ∀ j < first, KernelRup.Holds a (original j) := by
  intro j less
  have valid : j < sourceRows.length := by rwa [source_count]
  have mem : sourceRows[j] ∈ sourceRows := List.getElem_mem valid
  have memClause : Std.Sat.CNF.Clause.ofLiterals sourceRows[j] ∈ (coupledChecker 5).clauses := by
    exact List.mem_toArray.mpr (List.mem_map_of_mem mem)
  have yes := (Std.Sat.CNF.sat_iff_all_mem_sat.mp model) _ (Std.Sat.CNF.Internal.mem_iff.mpr memClause)
  rw [original, ite_eq_left less, List.getElem?_eq_getElem valid]
  simpa only [Std.Sat.CNF.Clause.literals_ofLiterals, Option.getD_some] using
    KernelRup.holds_literals_iff.mpr yes

theorem first_units_from_source (a : Nat → Bool) (model : (coupledChecker 5).eval a = true) :
    ∀ i (bound : i < derivedRows.size), KernelRup.Holds a derivedRows[i] := by
  intro i bound
  have width : steps.length = derivedRows.size := by decide +kernel
  have below : first + i < first + steps.length := by rw [width]; omega
  have result := checkedChunk_advances checked checked_alignment a (known_inputs a model) (first + i) below
  have derived : ¬ first + i < first := by omega
  simpa [original, derived, Nat.add_sub_cancel_left, Array.getElem?_eq_getElem bound] using result

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledPivotRupPrefix

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledPivotRupPrefix.checked_alignment
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledPivotRupPrefix.first_units_from_source
