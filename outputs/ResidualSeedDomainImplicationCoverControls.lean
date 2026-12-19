import ResidualSeedDomainImplicationCoverEntry
import ResidualSplitPathSeedBoundaryNecessityControls

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open BoundaryNecessity (target seed_signed)
open BoundaryNecessity.Controls (guardedPairs two_variable_conflict_forces_boundary)
open BranchAgreement (Lit)

private def unrelated (b : Bool) : CNF Nat :=
  [[(1,false),(2,true)],[(1,b),(3,true)],
   [(2,true),(4,true),(5,true)],[(3,true),(6,true),(7,true)]]

theorem one_literal_can_cover_disjoint_rows :
    ((unrelated false).filter fun r => decide (2 < r.length)).flatten.dedup.length = 6 ∧
    plan (unrelated false) = some [[(1,false),(2,true)],[(1,false),(3,true)],[(1,true)]] := by
  decide +kernel

theorem one_sign_breaks_the_shared_cover :
    (unrelated false).map (List.map Prod.fst) = (unrelated true).map (List.map Prod.fst) ∧
    (unrelated true).eval (fun _ => true) = true ∧ plan (unrelated true) = none := by
  decide +kernel

private def blocked := Hardness.construct guardedPairs
private def ctx := SeedBoundary.setup blocked
private def source := seededFormula ctx (compile blocked) (0,true)
private def bridge := present target false
private def body : CNF Nat := [bridge] :: base source
private theorem width : ∀ r ∈ guardedPairs, r.length ≤ 3 := by
  intro r hr
  simp only [guardedPairs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem opposite_seed_stops_before_the_graph :
    unitClash (seededFormula ctx (compile blocked) (0,false)) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem guarded_counterexample_now_shrinks :
    cheapPlan source = some body ∧
      (∃ d,trySeed ctx (compile blocked) (0,true) = some d) ∧
      (erase blocked).length < blocked.length := by
  have valid := two_variable_conflict_forces_boundary.1
  have root : 0 ∈ ([0,1,2,3,9,10,12] : List Nat) := by decide
  obtain ⟨a,width,autarky,sign⟩ := seed_signed (Hardness.construct_root_unit _) valid
  have known := BranchAgreement.close_sound width autarky (p := (0,true)) root sign
  have on : (base source).eval (encoded [0,1,2,3,9,10,12] a) = true :=
    frame_lifts width autarky known
  have bridgeSign : encoded [0,1,2,3,9,10,12] a bridge.1 = bridge.2 := by
    change encoded [0,1,2,3,9,10,12] a (present target false).1 = false
    rw [encoded_present]
    decide
  have got : cheapPlan source = some body := by decide +kernel
  have pays : Clause.eval (encoded [0,1,2,3,9,10,12] a) [bridge] = true :=
    (Clause.eval_eq_true_iff ..).mpr ⟨bridge,List.mem_cons_self,bridgeSign⟩
  have sat : body.Satisfiable := ⟨_,Bool.and_eq_true_iff.mpr ⟨pays,on⟩⟩
  have live : (0 : Nat) ∈ blocked.distinctVars := valid.2.1 root
  have narrow : ∀ r ∈ blocked, r.length ≤ 3 := Hardness.construct_width Controls.width
  have found := seed_recovers_of_cheapPlan (p := (0,true)) narrow live got sat
  exact ⟨got,⟨_,found⟩,shortened_of_seed (p := (0,true)) live found⟩

private def selectedNames (x y : Bool) : List Nat :=
  [0,1,2,3,9,Hardness.flags 3 x,Hardness.flags 4 y]

set_option maxRecDepth 24000 in
private theorem selectedCut_count (x y : Bool) :
    (TwoTerminal.outsideRows blocked (selectedNames x y)).length = 4 := by
  cases x <;> cases y <;> decide +kernel

attribute [local irreducible] first trySeed cheapPlan plan in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem guarded_counterexample_keeps_four_rows :
    blocked.length = 29 ∧ (erase blocked).length = 4 := by
  refine ⟨by decide +kernel,?_⟩
  cases hit : first blocked with
  | none =>
    obtain ⟨_,hasScope⟩ := guarded_counterexample_now_shrinks.2.1
    have rootListed : ((0,true) : Lit) ∈ ctx.1.2 := by decide +kernel
    unfold first at hit
    have none := List.findSome?_eq_none_iff.mp hit _ rootListed
    change trySeed ctx (compile blocked) (0,true) = Option.none at none
    rw [hasScope] at none
    contradiction
  | some d =>
    obtain ⟨nonempty,live,okay⟩ := first_scope_valid hit
    obtain ⟨root,_,reads⟩ := Hardness.construct_reads (f := guardedPairs) width nonempty live okay
    have good : BoundaryNecessity.SeedRegion blocked d := ⟨root,live,okay⟩
    have leftOut : 8 ∉ d := two_variable_conflict_forces_boundary.2 d good
    obtain ⟨a,_,isAutarky,rootTrue⟩ := seed_signed (Hardness.construct_root_unit _) good
    have pad {v : Nat} (atRow : [(0,false),(v,true)] ∈ blocked) : v ∈ d := by
      obtain ⟨q,hq,placed,sign⟩ := isAutarky _ atRow ⟨(0,false),List.mem_cons_self,List.mem_toFinset.mpr root⟩
      rcases List.mem_pair.mp hq with rfl | rfl
      · exact Bool.noConfusion (rootTrue.symm.trans sign)
      · exact List.mem_toFinset.mp placed
    have p1 : 1 ∈ d := pad (by decide +kernel)
    have p2 : 2 ∈ d := pad (by decide +kernel)
    have p3 : 3 ∈ d := pad (by decide +kernel)
    have rightIn : 9 ∈ d := by
      cases h : d.contains 9
      · exact (leftOut ((reads 2 (by decide) false).mpr h)).elim
      · exact List.contains_iff_mem.mp h
    let x := d.contains 11
    let y := d.contains 13
    have f10 : 10 ∈ d ↔ x = false := reads 3 (by decide) false
    have f11 : 11 ∈ d ↔ x = true := reads 3 (by decide) true
    have f12 : 12 ∈ d ↔ y = false := reads 4 (by decide) false
    have f13 : 13 ∈ d ↔ y = true := reads 4 (by decide) true
    let all := [0,1,2,3,8,9,10,11,12,13]
    have bounds : blocked.distinctVars.all all.contains = true := by decide +kernel
    have bounded : ∀ v ∈ d, v ∈ all := fun v on => List.contains_iff_mem.mp (List.all_eq_true.mp bounds v (live on))
    have shape (v : Nat) : v ∈ d ↔ v ∈ selectedNames x y := by
      by_cases inList : v ∈ all
      · simp only [all,List.mem_cons,List.not_mem_nil,or_false] at inList
        rcases inList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases hx : x <;> cases hy : y <;>
          simp [selectedNames,Hardness.flags,root,p1,p2,p3,leftOut,rightIn,f10,f11,f12,f13,hx,hy]
      · have covered : selectedNames x y ⊆ all := by cases x <;> cases y <;> decide
        exact ⟨fun yes => (inList (bounded _ yes)).elim,fun yes => (inList (covered yes)).elim⟩
    have cut : TwoTerminal.outsideRows blocked d = TwoTerminal.outsideRows blocked (selectedNames x y) := by
      apply List.filter_congr
      intro r _
      have same : TwoTerminal.touches d r = TwoTerminal.touches (selectedNames x y) r := by
        apply Bool.eq_iff_iff.mpr
        rw [TwoTerminal.touches_iff,TwoTerminal.touches_iff]
        exact exists_congr fun l => and_congr_right fun _ => shape l.1
      rw [same]
    have erased : erasedNames blocked = d := by rw [erasedNames,hit]; rfl
    rw [erase,erased,cut]
    exact selectedCut_count x y

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover.Controls
