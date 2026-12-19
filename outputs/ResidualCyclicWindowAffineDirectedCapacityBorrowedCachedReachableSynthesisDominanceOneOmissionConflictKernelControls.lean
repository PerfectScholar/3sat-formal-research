import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceOneOmissionConflictKernel
import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisPeerMatrix

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

private theorem singleton_survivors (ps : List Plan) (t : Key) :
    survivorsOf ps [t] = OneOmission.survivors ps t := by
  unfold survivorsOf OneOmission.survivors
  apply List.filter_congr
  intro q _
  simp only [List.contains_cons,List.contains_nil,Bool.or_false,bne]

theorem cap_one_agrees (o : PinOracle) (ps : List Plan) :
    (∃ qs, select 1 o ps = some qs) ↔ ∃ qs, OneOmission.select o ps = some qs := by
  rw [select_exact,OneOmission.select_exact]
  constructor
  · rintro ⟨picked,bound,works⟩
    rcases picked with _ | ⟨t,rest⟩
    · exact Or.inl (by simpa [survivorsOf] using works)
    · have nil : rest = [] := by simpa using bound
      subst rest
      rw [singleton_survivors] at works
      by_cases there : t ∈ ps.map target
      · exact Or.inr ⟨t,there,works⟩
      · have retained : OneOmission.survivors ps t = ps := by
          apply List.filter_eq_self.mpr
          intro q hq
          apply bne_iff_ne.mpr
          intro eq
          exact there (eq ▸ List.mem_map_of_mem hq)
        exact Or.inl (retained ▸ works)
  · rintro (all | ⟨t,_,works⟩)
    · exact ⟨[],by decide,by simpa [survivorsOf] using all⟩
    · exact ⟨[t],Nat.le_refl 1,by simpa only [singleton_survivors] using works⟩

private def key (v : Nat) : Key := [(v,true)]

def twoStars : Edges :=
  [(key 0,key 1),(key 0,key 2),(key 0,key 3),(key 4,key 5),(key 4,key 6),(key 4,key 7)]

theorem two_large_neighborhoods_force_both_centers :
    (compress 2 twoStars).map (fun a => (a.1.length,a.2.1,a.2.2.length)) = some (2,0,0) := by decide +kernel

theorem degree_screen_rejects_budget_one : compress 1 twoStars = none := by decide +kernel

def fiveCycle : Edges :=
  [(key 0,key 1),(key 1,key 2),(key 2,key 3),(key 3,key 4),(key 4,key 0)]

theorem degree_screen_keeps_cycle :
    (compress 2 fiveCycle).map (fun a => (a.1.length,a.2.1,a.2.2.length)) = some (0,2,5) := by decide +kernel

theorem residual_search_rejects_cycle : boundedCover 2 fiveCycle = none := by decide +kernel

def plan (j : Nat) : Plan :=
  (([(8*j+8,true),(8*j+9,true),(8*j+10,true)],(8*j+8,true)),
    (((8*j+11,true),(8*j+9,true)),((8*j+12,true),(8*j+10,true))))

def planList : List Plan := [plan 0,plan 1,plan 2,plan 3]

def bans : List (Nat × Nat) :=
  [(9,17),(11,17),(19,9),(25,33),(27,33),(35,25)]

def frame : CNF Nat := bans.map PeerMatrix.negativeRow

def demandRows : CNF Nat := planList.map target ++ planList.map witness

def view : PinOracle := (GuardImplicationTable.build frame,(0,true))

def position : Borrowed.Position := Borrowed.prepare (pinned frame (0,true)) demandRows

private theorem each_valid {q : Plan} (h : q ∈ planList) : Valid position q := by
  have here : q = plan 0 ∨ q = plan 1 ∨ q = plan 2 ∨ q = plan 3 := by simpa [planList] using h
  rcases here with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals decide +kernel

theorem checked_plan_list_uses_real_preparation : ∀ q ∈ planList, Valid position q :=
  fun _ used => each_valid used

theorem one_omission_cannot_cover_the_checked_plans : OneOmission.select view planList = none := by
  decide +kernel

theorem two_omissions_cover_the_checked_plans :
    (select 2 view planList).map List.length = some 2 := by decide +kernel

private def outputGuard : CNF Nat := [ [ (5,true),(6,true),(7,true) ] ]

private def autoFrame : CNF Nat :=
  frame ++ (List.range 4).flatMap fun j =>
    [PeerMatrix.negativeRow (8*j+10,5),PeerMatrix.negativeRow (8*j+12,5)]

private def autoRows : CNF Nat := planList.map target ++ outputGuard ++ planList.map witness

private def autoView : PinOracle := (GuardImplicationTable.build autoFrame,(0,true))

private def automaticPlans : List Plan := Cached.plans (Cached.prepare autoView autoRows)

theorem pipeline_proposes_all_five : automaticPlans.length = 5 := by decide +kernel

theorem pipeline_single_omission_fails : OneOmission.select autoView automaticPlans = none := by
  decide +kernel

theorem pipeline_two_omissions_produce_projection : (rescue 2 autoView autoRows).map List.length = some 3 := by
  decide +kernel

#print axioms cap_one_agrees
#print axioms two_large_neighborhoods_force_both_centers
#print axioms degree_screen_rejects_budget_one
#print axioms degree_screen_keeps_cycle
#print axioms residual_search_rejects_cycle
#print axioms checked_plan_list_uses_real_preparation
#print axioms one_omission_cannot_cover_the_checked_plans
#print axioms two_omissions_cover_the_checked_plans
#print axioms pipeline_proposes_all_five
#print axioms pipeline_single_omission_fails
#print axioms pipeline_two_omissions_produce_projection

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Controls
