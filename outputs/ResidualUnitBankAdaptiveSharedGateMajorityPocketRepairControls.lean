import ResidualUnitBankAdaptiveSharedGateMajorityPocketRepair

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Controls

open Cslib.Logic.PL Cslib.Complexity
open MajorityPocket (pocket)

set_option maxHeartbeats 450000
set_option maxRecDepth 2600

def positive : CNF Nat :=
  [[(0,true),(3,false),(4,false)],[(1,true),(3,true),(4,true)],
   [(0,false),(2,true),(3,false)],[(1,false),(2,false),(3,true)]]

abbrev positiveArea := pocket ((positive,1),0)

theorem previously_unchanged : MajorityPocket.contract positive = positive := by decide +kernel

theorem positive_starts_with_ternary : ∃ c ∈ (prepare positive positiveArea).1,c.length = 3 := by
  exact ⟨[(0,true),(3,false),(4,false)],by decide +kernel,rfl⟩

theorem positive_trim : trim (prepare positive positiveArea) = [[(3,false),(4,false)],[(3,true),(4,true)]] := by
  decide +kernel

theorem positive_check : check positive positiveArea = true := by decide +kernel

theorem positive_certificate : (TwoTerminal.localRows positive positiveArea).all
    (MajorityPocket.covers positiveArea (witness positive positiveArea)) = true :=
  witness_certified positive_check

theorem contracts_positive : contract positive = [] := by
  have used : positiveArea ∈ areas positive := pocket_listed (root := 1) (seed := 0)
    (by decide +kernel) (by decide +kernel) positive_check
  have all : ∀ c ∈ positive,TwoTerminal.touches positiveArea c = true := by decide +kernel
  change positive.filter (fun c => !TwoTerminal.touches (areas positive).flatten c) = []
  apply List.filter_eq_nil_iff.mpr
  intro c hc
  obtain ⟨l,hl,inside⟩ := (TwoTerminal.touches_iff positiveArea c).mp (all c hc)
  have removed : l.1 ∈ (areas positive).flatten := List.mem_flatten.mpr ⟨positiveArea,used,inside⟩
  have yes := (TwoTerminal.touches_iff (areas positive).flatten c).mpr ⟨l,hl,removed⟩
  simp [yes]

def blocked : CNF Nat :=
  [[(0,true),(1,true),(4,true)],[(0,false),(2,true),(4,true)],[(1,false),(2,true),(4,false)],
   [(2,false),(3,true),(4,true)],[(2,false),(3,true),(0,false)]]

abbrev blockedArea := pocket ((blocked,4),0)
abbrev blockedPlan := prepare blocked blockedArea

theorem missed_rows_alone_sat : (misses blockedPlan.1 blockedPlan.2.1).Satisfiable :=
  ⟨fun v => v == 0,by decide +kernel⟩

theorem blocked_trim : trim blockedPlan = [[(0,true),(1,true)],[(0,false)],[(1,false)]] := by
  decide +kernel

theorem blocked_check : check blocked blockedArea = false := by decide +kernel

theorem blocked_still_has_local_model : blockedPlan.1.Satisfiable :=
  ⟨fun v => v == 0 || v == 2 || v == 3,by decide +kernel⟩

theorem blocked_requires_change {a : Nat → Bool} (model : blockedPlan.1.eval a = true) : a 2 = true := by
  have each := (CNF.eval_eq_true_iff ..).mp model
  have someTrue := each [(0,true),(1,true)] (by decide +kernel)
  have first := each [(0,false),(2,true)] (by decide +kernel)
  have second := each [(1,false),(2,true)] (by decide +kernel)
  cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y,z] at someTrue first second ⊢

theorem thaw_one_name_resolves :
    let rest := trim (blockedPlan.1,blockedPlan.2.1,2 :: blockedPlan.2.2)
    BinaryCells.binary rest = true ∧ TwoSAT.solve rest = true := by
  decide +kernel

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Controls
