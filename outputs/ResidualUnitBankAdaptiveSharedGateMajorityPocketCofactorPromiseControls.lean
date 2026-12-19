import ResidualUnitBankAdaptiveSharedGateMajorityPocketCofactorPromiseNative

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Promise.Controls

open Cslib.Logic.PL Cslib.Complexity

abbrev contradicted := PairEraseSemantic.emptyCube

def oneFlip : CNF Nat := [[(0,true),(1,false),(2,false)]] ++ contradicted.drop 1

theorem oneFlip_shape : oneFlip.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

theorem same_support : (plant contradicted).map (List.map Prod.fst) =
    (plant oneFlip).map (List.map Prod.fst) := by decide +kernel

theorem same_probe :
    (plant contradicted).Satisfiable ∧ (plant oneFlip).Satisfiable ∧
      rejects (plant contradicted) target = false ∧ rejects (plant oneFlip) target = false :=
  ⟨plant_sat _,plant_sat _,cofactor_query_misses PairEraseSemantic.emptyCube_width,cofactor_query_misses oneFlip_shape⟩

theorem opposite_extensions :
    ¬ (cofactor (plant contradicted) target).Satisfiable ∧ (cofactor (plant oneFlip) target).Satisfiable := by
  have yes : oneFlip.Satisfiable := ⟨fun _ => true,by decide +kernel⟩
  exact ⟨fun witness => PairEraseSemantic.emptyCube_unsat ((cofactor_sat_iff PairEraseSemantic.emptyCube_width).mp witness),
    (cofactor_sat_iff oneFlip_shape).mpr yes⟩

theorem opposite_extensions_in_promised_language : plant contradicted ∉ Extension ∧ plant oneFlip ∈ Extension :=
  ⟨fun h => opposite_extensions.1 h.2,⟨plant_promised oneFlip_shape,opposite_extensions.2⟩⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Promise.Controls
