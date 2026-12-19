import ResidualColourPairForcedComponentDecision
import ResidualColourPairPhaseComponentsControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Controls

open Cslib.Logic.PL
open Erase (erase)
open Realize (node)
open TwoPortProjection.Discovery (mem_component)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (build)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

set_option maxHeartbeats 480000
set_option maxRecDepth 10000

private def odd : List Edge := [(0,1),(0,2),(1,2),(3,4),(5,6)]

private def core : Graph := (List.range 7,odd)

private def wires (broken : Bool) : List Edge :=
  [(0,1),(0,2),(3,4),(5,6),(0,3),(0,5)] ++
    (if broken then [(1,3),(2,3),(1,4),(2,4)] else [])

def graph (broken : Bool) : Graph := Realize.make core (wires broken)

def view (broken : Bool) : Erase.Pattern := Realize.view core (wires broken)

private theorem scoped_core : PairQuotient.ScopedEdges core := by
  have all : odd.all (fun e => decide (e.1 ∈ core.1 ∧ e.2 ∈ core.1)) = true := by decide +kernel
  exact fun e h => of_decide_eq_true (List.all_eq_true.mp all e h)

private theorem ordered (broken : Bool) : Realize.OrderedSupport core (wires broken) := by
  have all : (wires broken).all
      (fun e => decide (e.1 ∈ core.1 ∧ e.2 ∈ core.1 ∧ e.1 < e.2)) = true := by
    cases broken <;> decide +kernel
  exact fun e h => of_decide_eq_true (List.all_eq_true.mp all e h)

private theorem odd_mem (broken : Bool) (e : Edge) : e ∈ (erase (view broken)).2 ↔ e ∈ odd.map Realize.wire :=
  Realize.view_edges scoped_core

private theorem even_mem (broken : Bool) (e : Edge) :
    e ∈ table (view broken) ↔ e ∈ (wires broken).map Realize.wire :=
  Realize.view_table (ordered broken)

def keys : List Nat := [node 0,node 1,node 2,node 3,node 4,node 5,node 6]

private theorem exterior (broken : Bool) {v : Nat} : v ∈ (erase (view broken)).1 ↔ v ∈ keys :=
  Realize.view_exterior

def shownFrame (broken : Bool) : CNF Nat :=
  let es := odd.map Realize.wire
  let ps := ((wires broken).map Realize.wire).filter (fun e => es.contains e || es.contains (e.2,e.1))
  es.map (row false) ++ ps.map (row true)

theorem shown_mem (broken : Bool) (c : Clause Nat) :
    c ∈ frame (view broken) ↔ c ∈ shownFrame broken := by
  simp only [frame,active,shownFrame,List.mem_append,List.mem_map,List.mem_filter,odd_mem,even_mem,
    adjacent_iff,Bool.or_eq_true,List.contains_iff_mem]

def sample (a b : Bool) (v : Nat) : Bool :=
  v == node 0 || v == node (if a then 3 else 4) || v == node (if b then 5 else 6)

theorem sample_fits (broken a b : Bool) : (frame (view broken)).eval (sample a b) = true := by
  have small : (shownFrame broken).eval (sample a b) = true := by
    cases broken <;> cases a <;> cases b <;> decide +kernel
  exact (CNF.eval_eq_true_iff ..).mpr fun c h =>
    (CNF.eval_eq_true_iff ..).mp small c ((shown_mem broken c).mp h)

private theorem sample_values (a b : Bool) :
    sample a b (node 0) = true ∧ sample a b (node 1) = false ∧ sample a b (node 2) = false ∧
    sample a b (node 3) = a ∧ sample a b (node 4) = !a ∧ sample a b (node 5) = b ∧
    sample a b (node 6) = !b := by
  cases a <;> cases b <;> decide +kernel

theorem mesh {broken : Bool} {z : Nat → Bool} (fit : (frame (view broken)).eval z = true) :
    z (node 0) = true ∧ z (node 1) = false ∧ z (node 2) = false ∧
      z (node 4) = !z (node 3) ∧ z (node 6) = !z (node 5) := by
  obtain ⟨neg,pos⟩ := (frame_exact ..).mp fit
  have negative (e : Edge) (h : e ∈ odd.map Realize.wire) := neg e ((odd_mem broken e).mpr h)
  have positive (e : Edge) (he : e ∈ (wires broken).map Realize.wire) (hn : e ∈ odd.map Realize.wire) :=
    pos e (List.mem_filter.mpr ⟨(even_mem broken e).mpr he,adjacent_iff.mpr (.inl ((odd_mem broken e).mpr hn))⟩)
  have pos01 := positive (node 0,node 1) (by cases broken <;> decide) (by decide)
  have pos02 := positive (node 0,node 2) (by cases broken <;> decide) (by decide)
  have neg12 := negative (node 1,node 2) (by decide)
  have hub : z (node 0) = true := by
    cases h : z (node 0)
    · have a := pos01.resolve_left (by simp [h])
      have b := pos02.resolve_left (by simp [h])
      simp [a,b] at neg12
    · rfl
  refine ⟨hub,(negative (node 0,node 1) (by decide)).resolve_left (by simp [hub]),
    (negative (node 0,node 2) (by decide)).resolve_left (by simp [hub]),?_,?_⟩
  · have a := positive (node 3,node 4) (by cases broken <;> decide) (by decide)
    have b := negative (node 3,node 4) (by decide)
    cases h : z (node 3)
    · simpa [h] using a
    · simpa [h] using b
  · have a := positive (node 5,node 6) (by cases broken <;> decide) (by decide)
    have b := negative (node 5,node 6) (by decide)
    cases h : z (node 5)
    · simpa [h] using a
    · simpa [h] using b

theorem sampled {broken : Bool} {z : Nat → Bool} (fit : (frame (view broken)).eval z = true)
    {v : Nat} (live : v ∈ keys) : z v = sample (z (node 3)) (z (node 5)) v := by
  obtain ⟨a,b,c,d,e⟩ := mesh fit
  obtain ⟨s0,s1,s2,s3,s4,s5,s6⟩ := sample_values (z (node 3)) (z (node 5))
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at live
  rcases live with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a.trans s0.symm
  · exact b.trans s1.symm
  · exact c.trans s2.symm
  · exact s3.symm
  · exact d.trans s4.symm
  · exact s5.symm
  · exact e.trans s6.symm

theorem center_removed (broken : Bool) : node 0 ∉ remaining (prepare (view broken)) := by
  have forcedHub : forced (build (frame (view broken))) (node 0) true = true :=
    forced_exact.mpr fun _ fit => (mesh fit).1
  intro h
  have off := (List.mem_filter.mp h).2
  change (!forced (build (frame (view broken))) (node 0) true) = true at off
  simp only [forcedHub,Bool.not_true,Bool.false_eq_true] at off

theorem nonmembers_remain (broken : Bool) :
    node 1 ∈ remaining (prepare (view broken)) ∧ node 2 ∈ remaining (prepare (view broken)) := by
  have keep {v : Nat} (live : v ∈ keys) (out : sample true true v = false) :
      v ∈ remaining (prepare (view broken)) := by
    have outside := (exterior broken).mpr live
    by_contra deleted
    exact Bool.false_ne_true (out.symm.trans (removed_is_selected outside deleted (sample_fits broken true true)))
  exact ⟨keep (by decide) (by decide),keep (by decide) (by decide)⟩

def side (v : Nat) : Bool := decide (v < node 5)

private theorem edge_side (broken : Bool) {v w : Nat}
    (arc : Merge.Arc (reduced (prepare (view broken))).2 v w) : side v = side w := by
  have cover (e : Edge) (used : e ∈ (reduced (prepare (view broken))).2) : side e.1 = side e.2 := by
    have h : e ∈ (joint (view broken)).2 ∧
        e.1 ∈ remaining (prepare (view broken)) ∧ e.2 ∈ remaining (prepare (view broken)) := by
      change e ∈ (induce (joint (view broken)) (remaining (prepare (view broken)))).2 at used
      simpa only [induce,List.mem_filter,Bool.and_eq_true,List.contains_iff_mem] using used
    have all : (odd.map Realize.wire ++ (wires broken).map Realize.wire).all
        (fun e => (e.1 == node 0) || (e.2 == node 0) || (side e.1 == side e.2)) = true := by
      cases broken <;> decide +kernel
    have seen : e ∈ odd.map Realize.wire ++ (wires broken).map Realize.wire :=
      (List.mem_append.mp h.1).imp ((odd_mem broken e).mp) ((even_mem broken e).mp) |> List.mem_append.mpr
    have no0 : e.1 ≠ node 0 := fun eq => center_removed broken (eq ▸ h.2.1)
    have no1 : e.2 ≠ node 0 := fun eq => center_removed broken (eq ▸ h.2.2)
    simpa only [beq_eq_false_iff_ne.mpr no0,beq_eq_false_iff_ne.mpr no1,Bool.false_or,beq_iff_eq]
      using List.all_eq_true.mp all e seen
  exact arc.elim (cover (v,w)) (fun h => (cover (w,v) h).symm)

theorem sample_on_side {v : Nat} (used : v ∈ keys) (a b : Bool) :
    sample a b v = if side v then sample a false v else sample false b v := by
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases a <;> cases b <;> decide +kernel

theorem two_projections_per_piece (broken : Bool) :
    ∀ ns ∈ pieces (prepare (view broken)), AtMostTwoProjections (frame (view broken)) ns := by
  intro ns used
  obtain ⟨root,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  let choice (b : Bool) := if side root then sample b false else sample false b
  refine ⟨choice false,choice true,fun z fit => ?_⟩
  let b := if side root then z (node 3) else z (node 5)
  have eq (v : Nat) (h : v ∈ piece (prepare (view broken)) root) : z v = choice b v := by
    have path := mem_component.mp h
    have key : v ∈ keys := (exterior broken).mp (List.mem_filter.mp path.1).1
    have mode : side root = side v := Merge.walk_eq side (fun _ _ e => edge_side broken e) path.2
    rw [sampled fit key,sample_on_side key,← mode]
    cases tag : side root <;> simp [choice,b,tag]
  cases h : b
  · exact .inl (by simpa only [h] using eq)
  · exact .inr (by simpa only [h] using eq)

private theorem physical_path {v : Nat} (used : v ∈ keys) :
    Merge.Walk (joint (view false)).2 (node 0) v := by
  have neg {a b : Nat} (h : (a,b) ∈ odd.map Realize.wire) : Merge.Arc (joint (view false)).2 a b :=
    .inl (List.mem_append_left _ ((odd_mem false _).mpr h))
  have pos {a b : Nat} (h : (a,b) ∈ (wires false).map Realize.wire) : Merge.Arc (joint (view false)).2 a b :=
    .inl (List.mem_append_right _ ((even_mem false _).mpr h))
  have left : Merge.Walk (joint (view false)).2 (node 0) (node 3) := .single (pos (by decide))
  have right : Merge.Walk (joint (view false)).2 (node 0) (node 5) := .single (pos (by decide))
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .refl
  · exact .single (neg (by decide))
  · exact .single (neg (by decide))
  · exact left
  · exact left.tail (neg (by decide))
  · exact right
  · exact right.tail (neg (by decide))

private theorem old_part_is_whole {r : List Nat} (used : r ∈ regions (view false)) :
    r = (erase (view false)).1 := by
  obtain ⟨x,live,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  change ((erase (view false)).1.filter (Merge.connected (joint (view false)).2 x)) = _
  have left := physical_path ((exterior false).mp live)
  have all (v : Nat) (hv : v ∈ (erase (view false)).1) :
      Merge.connected (joint (view false)).2 x v = true :=
    (Merge.connected_exact ..).mpr
      ((TerminalCut.walk_reverse left).trans (physical_path ((exterior false).mp hv)))
  have eq := List.filter_congr (q := fun _ => true) all
  simpa only [List.filter_true] using eq

private theorem old_part_refuses {r : List Nat} (used : r ∈ regions (view false)) :
    decideRegion (view false,r) = none := by
  have fit (a b : Bool) : (localFrame (view false,r)).eval (sample a b) = true :=
    (CNF.eval_eq_true_iff ..).mpr fun c h =>
      (CNF.eval_eq_true_iff ..).mp (sample_fits false a b) c (List.mem_filter.mp h).1
  have inside {v : Nat} (h : v ∈ keys) : v ∈ r := (old_part_is_whole used).symm ▸ (exterior false).mpr h
  apply PhaseComponents.Controls.no_pivot_of_variation (view false,r) (sample false false) (fit false false)
  intro x
  by_cases touches : x = node 3 ∨ x = node 4
  · refine ⟨sample false true,fit false true,?_,node 5,inside (by decide),by decide +kernel⟩
    rcases touches with eq | eq <;> subst x <;> decide +kernel
  · have n3 : (x == node 3) = false := beq_eq_false_iff_ne.mpr (fun h => touches (.inl h))
    have n4 : (x == node 4) = false := beq_eq_false_iff_ne.mpr (fun h => touches (.inr h))
    refine ⟨sample true false,fit true false,by simp [sample,n3,n4],node 3,inside (by decide),by decide +kernel⟩

theorem report_undecided {answers : List (Option Bool)} (one : none ∈ answers)
    (all : ∀ a ∈ answers,a = none) : CutFactor.report answers = none := by
  have notFalse : answers.contains (some false) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    exact (by decide : some false ≠ (none : Option Bool)) (all _ (List.contains_iff_mem.mp hit))
  have notAll : answers.all (· == some true) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    exact (by decide : (none : Option Bool) ≠ some true) (beq_iff_eq.mp (List.all_eq_true.mp hit _ one))
  simp only [CutFactor.report,notFalse,notAll,Bool.false_eq_true,ite_false]

theorem old_refuses_positive : PhaseComponents.attempt (graph false,0) = none := by
  let p := view false
  let answers := (regions p).map fun r => decideRegion (p,r)
  have good : shape p = true := Realize.view_shape (ordered false)
  have used : atVertex p (node 0) ∈ regions p := part_mem ((exterior false).mpr (by decide))
  have mapped : decideRegion (p,atVertex p (node 0)) ∈ answers := List.mem_map_of_mem used
  have undef : none ∈ answers := old_part_refuses used ▸ mapped
  have all (a : Option Bool) (h : a ∈ answers) : a = none := by
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp h
    exact old_part_refuses mem
  change (if shape p then CutFactor.report answers else none) = none
  exact (ite_eq_left good).trans (report_undecided undef all)

private def shades (v : Nat) : Bool := v == node 2

private theorem positive_model :
    ∃ z d : Nat → Bool,(frame (view false)).eval z = true ∧ ResidualSigns (view false) z d := by
  let z := sample true true
  have inequalities : (odd.map Realize.wire).all
      (fun e => decide (z e.1 = false → z e.2 = false → shades e.1 ≠ shades e.2)) = true := by decide +kernel
  have equalities : ((wires false).map Realize.wire).all
      (fun e => decide (z e.1 = false → z e.2 = false → shades e.1 = shades e.2)) = true := by decide +kernel
  exact ⟨z,shades,sample_fits false true true,
    fun e h => of_decide_eq_true (List.all_eq_true.mp inequalities e ((odd_mem false e).mp h)),
    fun e h => of_decide_eq_true (List.all_eq_true.mp equalities e ((even_mem false e).mp h))⟩

private theorem broken_infeasible :
    ¬ ∃ z d : Nat → Bool,(frame (view true)).eval z = true ∧ ResidualSigns (view true) z d := by
  rintro ⟨z,d,fit,signs⟩
  obtain ⟨_,a,b,c,_⟩ := mesh fit
  have apart := signs.1 (node 1,node 2) ((odd_mem true _).mpr (by decide)) a b
  cases mode : z (node 3)
  · have left := signs.2 (node 1,node 3) ((even_mem true _).mpr (by decide)) a mode
    have right := signs.2 (node 2,node 3) ((even_mem true _).mpr (by decide)) b mode
    exact apart (left.trans right.symm)
  · have off : z (node 4) = false := by simpa only [mode,Bool.not_true] using c
    have left := signs.2 (node 1,node 4) ((even_mem true _).mpr (by decide)) a off
    have right := signs.2 (node 2,node 4) ((even_mem true _).mpr (by decide)) b off
    exact apart (left.trans right.symm)

theorem new_verdicts : attempt (graph false,0) = some true ∧ attempt (graph true,0) = some false := by
  have go (broken : Bool) : attempt (graph broken,0) = solvePrepared (prepare (view broken)) := by
    change (if shape (view broken) then solvePrepared (prepare (view broken)) else none) = _
    exact ite_eq_left (show shape (view broken) = true from Realize.view_shape (ordered broken))
  rw [go,go]
  constructor
  · obtain ⟨b,result⟩ := solve_prepared_total (two_projections_per_piece false)
    have yes := (solve_prepared_exact result).mpr positive_model
    simpa only [yes] using result
  · obtain ⟨b,result⟩ := solve_prepared_total (two_projections_per_piece true)
    cases b
    · exact result
    · exact (broken_infeasible ((solve_prepared_exact result).mp rfl)).elim

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Controls
