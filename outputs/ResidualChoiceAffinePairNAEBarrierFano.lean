import ResidualChoiceAffinePairNAEBarrierNative
import ResidualChoiceAffinePairPackedOracle
import ResidualHornPairAllDepthFixtures

/-! The Fano plane also defeats this saturation, although it has short incidence cycles. -/
namespace CanonicalResidual.ProjectionWidth.AffinePairSaturation.NAEBarrier

open Cslib.Logic.PL
open CanonicalResidual.NAE

set_option maxRecDepth 15000 in
set_option maxHeartbeats 10000000 in
private theorem packed_fano_refutes : Packed.refutes fano = false := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 10000000 in
private theorem packed_fano_single : Packed.findFailed fano = none := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 24000000 in
private theorem packed_fano_pair : Packed.learned fano = [] := by decide +kernel

private theorem lines : ∀ r ∈ fanoTriples, r.length = 3 ∧ r.Nodup := by decide +kernel

theorem fano_fixed :
    halted fano = false ∧ advance fano = fano :=
  fixed_of_empty_learning
    (matches_encodeRows fanoTriples (fun r hr => (lines r hr).2))
    (uniform_of_rows lines) (by decide +kernel)
    ((Packed.refutes_exact _).symm.trans packed_fano_refutes)
    ((Packed.findFailed_exact _).symm.trans packed_fano_single)
    ((Packed.learned_exact _).symm.trans packed_fano_pair)

theorem fano_rejects_neither :
    AffinePairSaturation.reject fano = false ∧ ¬ UnitReplay.Derivation fano := by
  have nodup : fano.Nodup := by decide +kernel
  have no : AffinePairSaturation.reject fano = false := by
    rw [AffinePairSaturation.reject,close_iterate,List.dedup_eq_self.mpr nodup,
      Function.iterate_fixed fano_fixed.2]
    exact fano_fixed.1
  exact ⟨no,fun proof => by have hit := proof.reject; simp [no] at hit⟩

theorem fano_exposes_incompleteness :
    (∀ r ∈ fano, r.length = 3) ∧ ¬ fano.Satisfiable ∧
      AffinePairSaturation.reject fano = false ∧ ¬ UnitReplay.Derivation fano := by
  refine ⟨?_,?_,fano_rejects_neither⟩
  · intro r hr
    obtain ⟨e,he,b,perm⟩ := matches_encodeRows fanoTriples (fun q hq => (lines q hq).2) r hr
    rw [perm.length_eq,NAE.row,List.length_map,Finset.length_toList,uniform_of_rows lines e he]
  · intro sat
    obtain ⟨a,model⟩ := sat
    exact fano_not_colored ⟨a,(encodeRows_coloring fanoTriples a).mp model⟩

end CanonicalResidual.ProjectionWidth.AffinePairSaturation.NAEBarrier
