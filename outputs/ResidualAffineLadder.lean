import ResidualAffineNormalized
import ResidualAffineParity
import ResidualProbeLimit

/-! Apply the affine refutation to the previous depth-four counterexample. -/
namespace CanonicalResidual.AffineCertificate

open Cslib.Logic.PL Cslib.Complexity SupportBlindReduction

def ladderGates : List Gate :=
  [(7,0,8,true),(0,1,9,false),(1,2,10,false),(2,3,11,false),
   (3,4,8,false),(4,5,9,false),(5,6,10,false),(6,7,11,false)]

private theorem ladder_rows : Probe.oddLadder = ladderGates.flatMap rows := by decide

private theorem ladder_width : ∀ r ∈ Probe.oddLadder, r.length ≤ 3 :=
  fun r hr => (Probe.oddLadder_width r hr).le

private theorem ladder_blocks : ∀ g ∈ ladderGates, Different g ∧ rows g ⊆ Probe.oddLadder := by
  intro g used
  refine ⟨?_,fun r hr => ladder_rows.symm ▸ List.mem_flatMap.mpr ⟨g,used,hr⟩⟩
  have checked : ladderGates.all (fun q => decide
    (q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1)) = true := by decide
  unfold Different
  exact of_decide_eq_true (List.all_eq_true.mp checked g used)

theorem ladder_inconsistent : ¬ XORSAT.Satisfiable (ladderGates.map equation) := by
  apply odd_balanced_unsat
  · apply balanced_of_pairs (es := List.range 12)
    decide
  · decide

theorem ladder_reject : reject Probe.oddLadder = true :=
  reject_of_rows (fun g used => (ladder_blocks g used).2) ladder_inconsistent

theorem ladder_normalized_reject : rejectWithHints (native Probe.oddLadder) = true :=
  reject_normalized ladder_width ladder_blocks ladder_inconsistent

theorem ladder_normalized_visible_declines : reject (native Probe.oddLadder) = false := by
  unfold reject
  rw [visible_empty (native_shape _)]
  decide

theorem ladder_rejected_by_entry :
    tryAffine Probe.oddLadder = some false ∧
      tryAffine (native Probe.oddLadder) = some false := by
  simp [tryAffine,rejects,ladder_reject,ladder_normalized_visible_declines,ladder_normalized_reject]

end CanonicalResidual.AffineCertificate

#print axioms CanonicalResidual.AffineCertificate.ladder_reject
#print axioms CanonicalResidual.AffineCertificate.ladder_normalized_reject
#print axioms CanonicalResidual.AffineCertificate.ladder_normalized_visible_declines
#print axioms CanonicalResidual.AffineCertificate.ladder_rejected_by_entry
#eval CanonicalResidual.AffineCertificate.reject CanonicalResidual.Probe.oddLadder
