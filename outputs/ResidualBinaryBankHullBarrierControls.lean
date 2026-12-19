import ResidualBinaryBankHullBarrierDual

namespace CanonicalResidual.BinaryBankHull.Barrier.Controls

open Cslib.Logic.PL Cslib.Complexity

private def full : CNF Nat := PairEraseSemantic.emptyCube

private def satisfiableTwin : CNF Nat := full.set 7 [(0,false),(1,true),(2,true)]

private theorem full_member_shape : full.IsExactThreeDistinct :=
  PairEraseSemantic.emptyCube_width

private theorem twin_shape : satisfiableTwin.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

private theorem twin_sat : satisfiableTwin.Satisfiable :=
  ⟨fun _ => false,by decide +kernel⟩

theorem same_bank_counts_and_names :
    (reduce full).length = 11 ∧ (reduce satisfiableTwin).length = 11 ∧
      names (reduce full) = names (reduce satisfiableTwin) := by
  decide +kernel

theorem same_compact_hull :
    compact (hull (reduce full)) = [] ∧ compact (hull (reduce satisfiableTwin)) = [] :=
  ⟨reduce_compact _,reduce_compact _⟩

theorem same_literal_hull : hull (reduce full) = hull (reduce satisfiableTwin) := by
  let taut := SignedPropagationSubstitution.tautology (V := Nat)
  have only (f : CNF Nat) : hull (reduce f) = (catalogue (reduce f)).filter taut := by
    unfold hull
    apply List.filter_congr
    intro r visible
    change entails (reduce f) r = SignedPropagationSubstitution.tautology r
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro yes
      have used : r ∈ hull (reduce f) := List.mem_filter.mpr ⟨visible,yes⟩
      exact only_tautological (f:=prepare f) used
    · intro yes
      exact (entails_iff (reduce_binary f) r).mpr (fun a _ =>
        (SilentPivot.tautology_iff_eval r).mp yes a)
  rw [only,only]
  simp only [catalogue,same_bank_counts_and_names.2.2]

theorem opposite_binary_representability :
    UnitShape (reduce full) ∧ UnitShape (reduce satisfiableTwin) ∧
      Representable (reduce full) ∧ ¬ Representable (reduce satisfiableTwin) := by
  refine ⟨reduce_unit_shape _,reduce_unit_shape _,?_,?_⟩
  · exact (reverse_iff_representable (reduce_binary _)).mp ((reduce_reverse _).mpr
      (fun h => PairEraseSemantic.emptyCube_unsat h.2))
  · intro rep
    exact (reduce_reverse _).mp ((reverse_iff_representable (reduce_binary _)).mpr rep) ⟨twin_shape,twin_sat⟩

theorem obstruction_distinguishes :
    ¬ (obstruction (reduce full)).Satisfiable ∧ (obstruction (reduce satisfiableTwin)).Satisfiable := by
  rw [obstruction_exact (reduce_unit_shape _),obstruction_exact (reduce_unit_shape _)]
  rw [reduce_reverse,reduce_reverse]
  exact ⟨fun h => h (fun yes => PairEraseSemantic.emptyCube_unsat yes.2),
    fun h => h ⟨twin_shape,twin_sat⟩⟩

end CanonicalResidual.BinaryBankHull.Barrier.Controls
