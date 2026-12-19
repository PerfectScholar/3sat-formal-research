import ResidualCyclicWindowAffineOneBitBranchSolver
import ResidualCyclicWindowAffineMarginalInterfaceControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.OneBitBranch.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open TwoTerminal (Names)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open Marginal.Controls (threeDirections)

set_option maxHeartbeats 5800000
set_option maxRecDepth 17000

def hub : Names := [0,1,2,3,4]

def pair (x y : Nat) : CNF Nat := [[(x,false),(y,true)],[(x,true),(y,false)]]

def hubBody : CNF Nat :=
  pair 0 1 ++ pair 0 2 ++ pair 0 3 ++ pair 0 4 ++ [[(0,false)]]

def wires : Rows := (List.range 5).map fun i => ⟨[i,5+i],false⟩

def star (bad : Bool) : State :=
  (wires,hubBody ++ [[(5,false)],[(6,false)],[(7,false)],[(8,false)],[(9,bad)]])

theorem star_layout (bad : Bool) :
    (Marginal.layout (star bad)).length = 6 ∧ hub ∈ Marginal.layout (star bad) := by
  cases bad <;> decide +kernel

theorem star_leaf_ranks (bad : Bool) :
    ((Marginal.layout (star bad)).filter (· != hub)).all
      (fun g => decide ((CutStream.cutRows (star bad).1 g).length = 1)) = true := by
  cases bad <;> decide +kernel

theorem star_hub_rank (bad : Bool) : (CutStream.cutRows (star bad).1 hub).length = 5 := by
  cases bad <;> decide +kernel

private theorem scope_irrelevant (es : Rows) {x y : Names}
    (same : ∀ v, v ∈ x ↔ v ∈ y) : CutStream.cutRows es x = CutStream.cutRows es y := by
  have outside (f : Rows) : outsideNames f x = outsideNames f y := by
    apply List.filter_congr
    intro v _
    apply Bool.eq_iff_iff.mpr
    simp [same v]
  unfold CutStream.cutRows CutStream.cutBoard Marginal.projectTo
  rw [outside es]

/-- Even an optimal linear order of these six ordinary components needs a
middle cut of rank three. This checks the 20 unordered middle cuts. -/
theorem middle_rank_any_order (bad : Bool) {gs : List Names} (order : gs.Perm (Marginal.layout (star bad))) :
    (CutStream.cutRows (star bad).1 (gs.take 3).flatten).length = 3 := by
  let layout := Marginal.layout (star bad)
  let head := gs.take 3
  let canon := layout.filter head.contains
  have checked : (layout.sublistsLen 3).all
      (fun p => decide ((CutStream.cutRows (star bad).1 p.flatten).length = 3)) = true := by
    cases bad <;> decide +kernel
  have headLen : head.length = 3 := by
    have count := order.length_eq.trans (star_layout bad).1
    simp [head,count]
  have dag : head.Nodup :=
    (order.nodup_iff.mpr (Bridge.groups_nodup ([],Marginal.ambient (star bad)))).take
  have same (g : Names) : g ∈ canon ↔ g ∈ head := by
    simp only [canon,List.mem_filter,List.contains_iff_mem]
    exact ⟨And.right,fun hg => ⟨order.mem_iff.mp (List.mem_of_mem_take hg),hg⟩⟩
  have nd : canon.Nodup := (Bridge.groups_nodup ([],Marginal.ambient (star bad))).filter _
  have perm : canon.Perm head := by
    apply List.perm_of_nodup_nodup_toFinset_eq nd dag
    ext g
    simp only [List.mem_toFinset,same]
  have canonLen : canon.length = 3 := perm.length_eq.trans headLen
  have included : canon ∈ layout.sublistsLen 3 := List.mem_sublistsLen.mpr ⟨List.filter_sublist,canonLen⟩
  have rank := of_decide_eq_true (List.all_eq_true.mp checked canon included)
  have cutMem (v : Nat) : v ∈ head.flatten ↔ v ∈ canon.flatten := by
    simp only [List.mem_flatten,same]
  exact (congrArg List.length (scope_irrelevant (star bad).1 cutMem)).trans rank

theorem star_sat : Satisfiable (star false) := by
  refine ⟨fun _ => false,?_,by decide⟩
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  rfl

theorem star_unsat : ¬ Satisfiable (star true) := by
  rintro ⟨a,ra,cnf⟩
  have clause (r : Clause Nat) (seen : r ∈ (star true).2) : r.eval a = true :=
    (CNF.eval_eq_true_iff ..).mp cnf r seen
  have off : a 0 = false := by
    simpa [Clause.eval_cons,Literal.eval] using clause [(0,false)] (by simp [star,hubBody,pair])
  have on : a 9 = true := by
    simpa [Clause.eval_cons,Literal.eval] using clause [(9,true)] (by simp [star,hubBody,pair])
  have gate := clause [(0,true),(4,false)] (by simp [star,hubBody,pair])
  have law : a 4 + (a 9 + 0) = false := ra ⟨[4,9],false⟩ (by decide)
  have endOn : a 4 = true := by
    rw [on] at law
    cases h : a 4 <;> simp_all
  simp [Clause.eval_cons,Literal.eval,off,endOn] at gate

theorem two_centers_need_more :
    ((book 0 threeDirections).filter (fun x => x.2.isNone)).length = 2 := by
  decide +kernel

#print axioms star_layout
#print axioms star_leaf_ranks
#print axioms star_hub_rank
#print axioms middle_rank_any_order
#print axioms star_sat
#print axioms star_unsat
#print axioms two_centers_need_more

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.OneBitBranch.Controls
