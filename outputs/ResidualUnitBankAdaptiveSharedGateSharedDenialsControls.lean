import ResidualUnitBankAdaptiveSharedGateSharedDenialsSweep

/-! Each side has an open cell rejected by the other side at the same cut. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.SharedDenials.Controls

open Cslib.Logic.PL
open BinaryTorsoPath.TwoCut (Query Profile regions)

set_option maxHeartbeats 1900000
set_option maxRecDepth 6500

def firstBody : CNF Nat :=
  [[(0,true),(2,false),(3,false)],[(0,true),(2,false),(3,true)],[(0,true),(2,true),(3,false)],
   [(1,false),(2,true)],[(1,false),(2,false)]]

def secondBody : CNF Nat :=
  [[(1,false),(4,false),(5,false)],[(1,false),(4,false),(5,true)],[(1,false),(4,true),(5,false)],
   [(0,true),(1,true),(4,true)],[(0,true),(1,true),(4,false)]]

def source : CNF Nat := firstBody ++ secondBody
def query : Query := (source,(0,1))

def firstArea : List Nat := [2,3]
def secondArea : List Nat := [4,5]

theorem discovered : regions query = [secondArea,firstArea] := by decide +kernel

theorem first_partial : PairPart.profile query firstArea = ((none,some false),(some true,some false)) := by
  decide +kernel

theorem second_partial : PairPart.profile query secondArea = ((some false,none),(some true,none)) := by
  decide +kernel

theorem prior_offers_none : ∀ s ∈ regions query, PairPart.offer query s = none := by
  intro s used
  rw [discovered] at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  have apart : (query.2.1 == query.2.2) = false := rfl
  rcases used with rfl | rfl
  · simp only [PairPart.offer,apart,Bool.false_eq_true,ite_false,second_partial]
    decide
  · simp only [PairPart.offer,apart,Bool.false_eq_true,ite_false,first_partial]
    decide

theorem shared_report : report query = (((some false,some false),(none,some false)),[secondArea,firstArea]) := by
  rw [report,entries,discovered]
  decide +kernel

theorem both_selected : firstArea ∈ (report query).2 ∧ secondArea ∈ (report query).2 := by
  rw [shared_report]
  decide

theorem shared_offer : offer query = some (report query,
    [[(0,true),(1,true)],[(0,true),(1,false)],[(0,false),(1,false)]]) := by
  have nonempty : (report query).2 ≠ [] := by rw [shared_report]; decide
  rw [offer_complete (q := query) (by decide) nonempty]
  congr 1

theorem one_remaining_pair (a : Nat → Bool) : (guard query).eval a = true ↔ a 0 = true ∧ a 1 = false := by
  rw [guard,PairPart.emit_eval,shared_report]
  change BinaryTorsoPath.TwoCut.valueAt (a 0,a 1) ((some false,some false),(none,some false)) ≠ some false ↔ _
  cases a 0 <;> cases a 1 <;> decide

theorem ordinary_scheduler_changes_source : step source ≠ source := by
  have width : ∀ r ∈ source,r.length ≤ 3 := by decide +kernel
  intro unchanged
  have stopped := (step_fixed_iff width).mp unchanged
  have listed : (0,1) ∈ BinaryTorsoPath.TwoCut.candidates source := by decide +kernel
  have never := (pick_none_iff source).mp stopped (0,1) listed (by decide)
  change (report query).2 = [] at never
  rw [shared_report] at never
  change secondArea :: [firstArea] = [] at never
  cases never

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.SharedDenials.Controls
