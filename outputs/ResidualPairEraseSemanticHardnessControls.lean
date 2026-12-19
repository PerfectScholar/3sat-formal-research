import ResidualPairEraseSemanticHardnessNative

namespace CanonicalResidual.PairEraseSemantic

open Cslib.Logic.PL Cslib.Complexity

def liveCube : CNF Nat :=
  emptyCube.set 0 [(0,true),(1,false),(2,false)]

theorem liveCube_width : liveCube.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

theorem liveCube_sat : liveCube.Satisfiable :=
  ⟨fun _ => true,by decide +kernel⟩

theorem same_support :
    (raw emptyCube).map (List.map Prod.fst) = (raw liveCube).map (List.map Prod.fst) := by
  decide +kernel

theorem one_sign_change :
    (((raw emptyCube).flatten.zip (raw liveCube).flatten).filter (fun (l,r) => l.2 != r.2)).length = 1 := by
  decide +kernel

theorem opposite_erasures : CanErase (raw emptyCube) ∧ ¬ CanErase (raw liveCube) :=
  ⟨(raw_exact emptyCube_width).mpr emptyCube_unsat,
    fun yes => (raw_exact liveCube_width).mp yes liveCube_sat⟩

theorem both_declined :
    PairCoveredErase.safe (raw emptyCube,pair) = false ∧
    PairCoveredErase.safe (raw liveCube,pair) = false :=
  ⟨coverage_declines_raw emptyCube_width,coverage_declines_raw liveCube_width⟩

theorem both_satisfiable : (raw emptyCube).Satisfiable ∧ (raw liveCube).Satisfiable :=
  ⟨raw_sat _,raw_sat _⟩

end CanonicalResidual.PairEraseSemantic
