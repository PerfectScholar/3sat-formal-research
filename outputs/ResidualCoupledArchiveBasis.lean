import ResidualFramedRows
import ResidualCoupledArchiveFive
import ResidualMonotoneOrdinalFive

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledArchive

open SupportSynthesis (coupledChecker fastSourceFive fastSourceFive_eq)

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem checkedRows : rows = fastSourceFive := by decide +kernel

private theorem frameWidths : frames.all (fun frame => frame.length == width) = true := by decide +kernel

private theorem shortTail : tail.length ≤ width := by decide +kernel

theorem row_count : rows.length = 15931 := by decide +kernel

def rowAt (j : Nat) : Option KernelRup.Row := FramedRows.at? width frames tail j

theorem rowAt_eq (j : Nat) : rowAt j = rows[j]? := by
  exact FramedRows.at?_eq_getElem? (by decide) (fun r member =>
    beq_iff_eq.mp (List.all_eq_true.mp frameWidths r member)) shortTail j

theorem checker_eq_archive : coupledChecker 5 = ⟨(rows.map Std.Sat.CNF.Clause.ofLiterals).toArray⟩ := by
  unfold coupledChecker
  rw [checkedRows, fastSourceFive_eq]

theorem modeled_rowAt {a : Nat → Bool} (model : (coupledChecker 5).eval a = true) {j : Nat} (bound : j < 15931) :
    KernelRup.Holds a ((rowAt j).getD []) := by
  have inRows : j < rows.length := row_count.symm ▸ bound
  have listed : Std.Sat.CNF.Clause.ofLiterals rows[j] ∈ (coupledChecker 5).clauses := by
    rw [checker_eq_archive]
    exact List.mem_toArray.mpr (List.mem_map_of_mem (List.getElem_mem inRows))
  have holds := (Std.Sat.CNF.sat_iff_all_mem_sat.mp model) _ (Std.Sat.CNF.Internal.mem_iff.mpr listed)
  rw [rowAt_eq, List.getElem?_eq_getElem inRows]
  simpa only [Std.Sat.CNF.Clause.literals_ofLiterals, Option.getD_some] using
    KernelRup.holds_literals_iff.mpr holds

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledArchive

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledArchive.checker_eq_archive
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledArchive.modeled_rowAt
