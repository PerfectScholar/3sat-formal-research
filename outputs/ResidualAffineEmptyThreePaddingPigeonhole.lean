import ResidualAffineEmptyThreePadding
import ResidualUnitCutWidthPigeonhole

namespace CanonicalResidual.AffineEmptyThreeEncoding.Padding

open Cslib.Logic.PL
open CNF (PHPExtVar pigeonholeExt mem_pigeonholeExt phpStartClause phpStopClause phpStepClause phpExtHoleClause)
open CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls
  (pigeonhole pigeonhole_width pigeonhole_unsat)
open CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure

set_option maxHeartbeats 720000
set_option maxRecDepth 19000

theorem pigeonhole_shape (m n : Nat) : Shape (pigeonhole m n) := by
  intro c used
  have width := pigeonhole_width m n c used
  obtain ⟨r,source,rfl⟩ := List.mem_map.mp used
  have nonempty : r ≠ [] := by
    rcases mem_pigeonholeExt.mp source with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,i',j,_,rfl⟩ <;>
      simp [phpStartClause,phpStopClause,phpStepClause,phpExtHoleClause]
  have distinct : (r.map Prod.fst).Nodup := by
    rcases mem_pigeonholeExt.mp source with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,i',j,order,rfl⟩
    · simp [phpStartClause]
    · simp [phpStopClause]
    · have separated : j.castSucc ≠ j.succ := by
        intro eq
        have nEq := congrArg Fin.val eq
        simp only [Fin.val_castSucc,Fin.val_succ] at nEq
        omega
      simp [phpStepClause,separated]
    · simp [phpExtHoleClause,Fin.ne_of_lt order]
  refine ⟨fun empty => nonempty (List.map_eq_nil_iff.mp empty),width,?_⟩
  have codes := List.Nodup.map Encodable.encode_injective distinct
  simpa only [Clause.relabel,List.map_map,Function.comp_def,Prod.map_fst] using codes

private theorem first_input {f proof : CNF Nat} {r : Clause Nat} (valid : f.IsProof proof) (used : r ∈ proof) :
    ∃ c ∈ f, c ∈ proof := by
  induction valid generalizing r with
  | nil => exact (List.not_mem_nil used).elim
  | mem _ input _ => exact ⟨_,input,List.mem_cons_self⟩
  | @resolvent ls p q v prior left right pos neg ih =>
    obtain ⟨c,source,saved⟩ := ih left
    exact ⟨c,source,List.mem_cons_of_mem _ saved⟩

private theorem exact_width_floor {f : CNF Nat} {w : Nat} (shape : f.IsExactThreeDistinct)
    (refutation : f.RefutableInWidth w) : 3 ≤ w := by
  obtain ⟨lines,proof,empty,limit⟩ := refutation
  obtain ⟨c,input,listed⟩ := first_input proof empty
  have exactC := shape c input
  have size : c.width = 3 := by
    rw [Clause.width,List.toFinset_card_of_nodup (exactC.2.of_map Prod.fst),exactC.1]
  exact size ▸ limit c listed

def family (m n : Nat) : CNF Nat := build (pigeonhole m n)

theorem family_normal_form (m n : Nat) :
    (family m n).IsExactThreeDistinct ∧ AffineCertificate.extract (family m n) = [] ∧
      (family m n).length ≤ 12 * (pigeonhole m n).length :=
  ⟨(build_shape (pigeonhole_shape m n)).1,(build_shape (pigeonhole_shape m n)).2,build_length_le _⟩

theorem family_unsat {m n : Nat} (crowded : n < m) : ¬ (family m n).Satisfiable :=
  fun yes => pigeonhole_unsat crowded ((build_satisfiable (pigeonhole_shape m n)).mp yes)

theorem family_width_lower {m n w : Nat} (refutation : (family m n).RefutableInWidth w) : n ≤ w := by
  have three := exact_width_floor (family_normal_form m n).1 refutation
  exact UnitCutWidth.pigeonhole_holes_le_width ((build_width_iff three (pigeonhole_shape m n)).mp refutation)

theorem family_mixed_declines {m n : Nat} (crowded : n < m) (more : 5 < n) :
    AffineFeedback.run (family m n) = none := by
  have form := family_normal_form m n
  exact Width.run_undecided_of_no_width_five (fun r used => (form.1 r used).1.le) form.2.1
    (family_unsat crowded) (fun proof => (Nat.not_le.mpr more) (family_width_lower proof))

theorem exact_seven_pigeons_six_holes :
    (family 7 6).IsExactThreeDistinct ∧ ¬ (family 7 6).Satisfiable ∧ AffineFeedback.run (family 7 6) = none :=
  ⟨(family_normal_form 7 6).1,family_unsat (by decide),family_mixed_declines (by decide) (by decide)⟩

theorem exact_seven_pigeons_six_holes_count : (family 7 6).length = 1050 := by
  decide +kernel

end CanonicalResidual.AffineEmptyThreeEncoding.Padding
