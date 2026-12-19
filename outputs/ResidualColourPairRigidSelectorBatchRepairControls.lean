import ResidualColourPairRigidSelectorBatchRepair
import ResidualColourPairRigidSelectorTwoDirectionsControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open TwoTerminal (localRows mem_local)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair
  (expose regional)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (region_cover region_unique componentQuery)
open CanonicalResidual.TwoTerminal.SignedIncidence.Components (block_walk discover_mem catalogue)
open PhaseJoin.Cofactor.Blocks (block_cases)
open TwoDirections.Controls (coordinateUnits)

namespace Certified
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair
  (ready touched inside covers_exact shift select candidates)
end Certified

local notation "mathBank" =>
  CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.bank
local notation "mathStep" =>
  CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.step
local notation "clauseRegions" =>
  CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.regions

private theorem singleton_shape {xs : List Nat} {v : Nat}
    (unique : xs.Nodup) (present : v ∈ xs) (only : ∀ x ∈ xs,x = v) : xs = [v] := by
  cases xs with
  | nil => simp at present
  | cons x ys =>
    have eq := only x List.mem_cons_self
    subst x
    have tail : ys = [] := by
      by_contra h
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil ys h
      have same := only y (List.mem_cons_of_mem _ hy)
      exact (List.nodup_cons.mp unique).1 (same ▸ hy)
    simp [tail]

private theorem unit_walk {n x y : Nat}
    (hop : Relation.ReflTransGen (TwoTerminal.SignedIncidence.Components.hop (componentQuery (coordinateUnits n))) x y) :
    y = x := by
  induction hop with
  | refl => rfl
  | tail _ edge back =>
    obtain ⟨_,r,valid,⟨u,atX⟩,⟨v,atY⟩⟩ := edge
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp valid
    have hx := congrArg Prod.fst (List.mem_singleton.mp atX)
    have hy := congrArg Prod.fst (List.mem_singleton.mp atY)
    exact (hy.trans hx.symm).trans back

private theorem singleton_region {n v : Nat} (live : v ∈ (coordinateUnits n).vars) :
    [v] ∈ clauseRegions (coordinateUnits n) := by
  obtain ⟨ns,listed,here⟩ := region_cover live
  have catalogueEntry : ns ∈ catalogue (componentQuery (coordinateUnits n)) := discover_mem.mp listed
  obtain ⟨root,active,picked⟩ := block_cases catalogueEntry
  have pathV := unit_walk (block_walk active picked here)
  have same : ns = [v] := singleton_shape (region_unique listed) here
    (fun w hw => (unit_walk (block_walk active picked hw)).trans pathV.symm)
  exact same ▸ listed

private theorem unit_response {n v : Nat} (hv : v < n) :
    regional ([],coordinateUnits n) [v] = some [v] := by
  let f := localRows (coordinateUnits n) [v]
  have one : [(v,true)] ∈ f :=
    mem_local.mpr ⟨List.mem_map_of_mem (List.mem_range.mpr hv), (v,true),List.mem_cons_self,List.mem_cons_self⟩
  have all (r : Clause Nat) (hr : r ∈ f) : r = [(v,true)] := by
    obtain ⟨whole,l,h,lives⟩ := mem_local.mp hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp whole
    have lit : l = (i,true) := List.mem_singleton.mp h
    have same : i = v := by simpa [lit] using lives
    simp [same]
  have vars : f.distinctVars = [v] := by
    apply singleton_shape (CNF.nodup_distinctVars _)
    · exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,one,true,List.mem_cons_self⟩)
    · intro x hx
      obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hx)
      have uses := congrArg Prod.fst (List.mem_singleton.mp (by rwa [← all r hr]))
      exact uses
  have ready : Certified.ready [] f [v] = true := by
    have touched : Certified.touched [v] [(v,true)] = true := by simp [Certified.touched]
    have add : [(v,true)] ∈ Certified.inside [v] f := List.mem_filter.mpr ⟨one,touched⟩
    have nonempty : !(Certified.inside [v] f).isEmpty = true := by
      cases h : Certified.inside [v] f with
      | nil => rw [h] at add; exact (List.not_mem_nil add).elim
      | cons => rfl
    refine Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨nonempty,rfl⟩,(Certified.covers_exact ..).mpr ?_⟩
    intro a _
    have fits (b : Nat → Bool) (bit : b v = true) : (Certified.inside [v] f).eval b = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      rw [all r (List.mem_filter.mp used).1]
      simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,bit]
    cases h : a v
    · exact .inr (fits _ (by simp [Certified.shift,h,← Bool.zero_eq_false]))
    · exact .inl (fits _ h)
  have empty : Certified.inside [] f = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    rw [all r hr]
    simp [Certified.touched]
  have denied : Certified.ready [] f [] = false := by simp [Certified.ready,empty]
  have found : Certified.select [] f = some [v] := by
    unfold Certified.select Certified.candidates PhaseJoin.AffineWidthTwo.supports
    rw [vars]
    simp [List.find?,denied,ready]
  change ((CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.response
    [] f).filter fun modes => modes.all ([v] : List Nat).contains) = some [v]
  simp [CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.response,found]

theorem independent_units_one_sweep (n : Nat) : mathStep [] (coordinateUnits n) = [] := by
  by_contra h
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil (mathStep [] (coordinateUnits n)) h
  obtain ⟨source,after⟩ := List.mem_filter.mp used
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp source
  have live := CNF.mem_vars.mpr
    (show ∃ r ∈ coordinateUnits n, ∃ b, (v,b) ∈ r from
      ⟨[(v,true)],List.mem_map_of_mem hv,true,List.mem_cons_self⟩)
  have selected : [v] ∈ mathBank ([],coordinateUnits n) := List.mem_filterMap.mpr
    ⟨[v],singleton_region live,unit_response (List.mem_range.mp hv)⟩
  have within : v ∈ (mathBank ([],coordinateUnits n)).flatten := List.mem_flatten.mpr ⟨[v],selected,List.mem_cons_self⟩
  have hit : Certified.touched (mathBank ([],coordinateUnits n)).flatten [(v,true)] = true := by
    exact List.any_eq_true.mpr ⟨(v,true),List.mem_cons_self,List.contains_iff_mem.mpr within⟩
  simp [hit] at after

private def rings : CNF Nat :=
  [[(0,false),(1,true)],[(1,false),(2,true)],[(2,true),(3,true)],[(3,true),(0,true)],
   [(4,false),(5,true)],[(5,false),(6,true)],[(6,true),(7,true)],[(7,true),(4,true)]]

private def pack : Mixed :=
  ([⟨[0,1,2,3],false⟩,⟨[4,5,6,7],false⟩,⟨[0,4,50],false⟩] ++
    (List.range 8).map (fun v => ⟨[v,v+10],false⟩),rings)

private def coupled : Mixed :=
  ([⟨[0,1],false⟩],[[(0,true)],[(1,false)]])

theorem packed_rings_sat : Satisfiable pack := by
  refine ⟨fun v => v != 50,?_,by decide⟩
  intro e used
  rcases List.mem_append.mp used with fixed | other
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at fixed
    rcases fixed with rfl | rfl | rfl <;> decide
  · obtain ⟨v,range,rfl⟩ := List.mem_map.mp other
    have inside := List.mem_range.mp range
    interval_cases v <;> decide

/-- info: (none, none, some true, 2, 0) -/
#guard_msgs in
#eval let start := expose pack
  (BlockRepair.SharedFlip.direct pack,TwoDirections.TwoFlips.direct pack,
    RegionalRepair.direct pack,(mathBank start).length,(mathStep start.1 start.2).length)

/-- info: (some true, none, []) -/
#guard_msgs in
#eval (RegionalRepair.direct ([],coupled.2),RegionalRepair.direct coupled,mathBank (expose coupled))

theorem coupled_unsat : ¬ Satisfiable coupled := by
  rintro ⟨a,rows,clauses⟩
  have e := rows ⟨[0,1],false⟩ (by simp [coupled])
  have scan := (CNF.eval_eq_true_iff ..).mp clauses
  have x := scan [(0,true)] (by simp [coupled])
  have y := scan [(1,false)] (by simp [coupled])
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval] at x y
  simp [AffineEquation.Holds,x,y,← Bool.zero_eq_false] at e

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves TwoDirections.Controls.cyclic_entry_regression.1,
    attempt_preserves TwoDirections.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.Controls
