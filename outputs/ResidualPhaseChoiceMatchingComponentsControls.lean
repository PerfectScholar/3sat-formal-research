import ResidualPhaseChoiceMatchingComponents

namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingComponents.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 6500000
set_option maxRecDepth 12500

private def binaryMenu : Clause Nat := [(0,true),(1,true)]
private def portal : Domain := (binaryMenu,6)

private def domain (joined : Bool) (i : Nat) : Domain :=
  (if joined && (i == 0 || i == 3) then binaryMenu ++ [(2,true)] else binaryMenu,i)

private def vertices (joined : Bool) : List Domain :=
  (List.range 6).map (domain joined) ++ if joined then [portal] else []

private def sameBlock (relaxed : Bool) (u v : Choice) : Bool :=
  if u.1 % 3 == 0 && u.1 != v.1 then
    if u.2.1 == 0 then (v.2.1 != 0) && !(v.1 % 3 == 1 && v.2.1 == 1)
    else if u.2.1 == 1 then
      if relaxed && v.1 % 3 == 2 then true else (v.2.1 != 1) && !(v.1 % 3 == 2 && v.2.1 == 0)
    else true
  else if u.1 % 3 != 0 && v.1 % 3 != 0 && u.1 != v.1 then u.2.1 != v.2.1
  else true

private def directed (left right : Bool) (u v : Choice) : Bool :=
  if u.1 == 6 then !((v.1 == 0 || v.1 == 3) && v.2.1 == 2)
  else if u.1 / 3 == v.1 / 3 then sameBlock (if u.1 < 3 then left else right) u v
  else true

def fixture (left right joined : Bool) : State :=
  let ds := vertices joined
  let cs := options ds
  (ds,cs.flatMap fun u =>
    (cs.filter fun v => directed left right u v && directed left right v u).map (u,·))

private theorem fixture_unique (left right joined : Bool) : Unique (fixture left right joined) := by
  cases joined
  · change [0,1,2,3,4,5].Nodup
    decide
  · change [0,1,2,3,4,5,6].Nodup
    decide

private def badTriangle (s : State) (shift : Nat) : Bool :=
  MatchingPivot.triangle s (shift+1,(1,true)) (shift,(0,true)) (shift+2,(0,true))

private theorem unpinned_triangle (left right joined : Bool) : badTriangle (fixture left right joined) 0 = true := by
  cases left <;> cases right <;> cases joined <;> decide +kernel

private theorem pin_triangles (left right joined : Bool) :
    let s := fixture left right joined
    s.1.all (fun d => d.1.all (fun x =>
      badTriangle (MatchingPivot.pin s (d,x)) (if d.2 < 3 then 3 else 0))) = true := by
  cases left <;> cases right <;> cases joined <;> decide +kernel

theorem single_global_pivot_declines (left right joined : Bool) :
    MatchingPivot.attempt (fixture left right joined) = none := by
  let s := fixture left right joined
  have live : s.1.all (fun d => !d.1.isEmpty) = true := by
    change (vertices joined).all (fun d => !d.1.isEmpty) = true
    cases joined <;> decide +kernel
  have globalDeclines : MatchingPivot.matchAttempt s = none :=
    MatchingPivot.triangle_forces_decline (unpinned_triangle left right joined)
  have splitsDecline : MatchingPivot.pivotAttempt s = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro d hd
    have localReplies : MatchingPivot.branchAnswers s d = d.1.map (fun _ => none) := by
      apply List.map_congr_left
      intro x hx
      have obstruction := List.all_eq_true.mp (List.all_eq_true.mp (pin_triangles left right joined) d hd) x hx
      exact MatchingPivot.triangle_forces_decline obstruction
    have nonempty : d.1 ≠ [] := fun h => by simpa [h] using List.all_eq_true.mp live d hd
    unfold MatchingPivot.split
    rw [localReplies]
    cases h : d.1 with
    | nil => exact (nonempty h).elim
    | cons x xs => simp [MatchingPivot.summarize]
  simp [MatchingPivot.attempt,s,globalDeclines,splitsDecline]

theorem independent_components :
    (components (fixture false true false)).map List.length = [3,3] := by decide +kernel

theorem split_rejects_one_bad_component : componentAttempt (fixture false true false) = some false := by
  decide +kernel

theorem split_accepts_both_components : componentAttempt (fixture true true false) = some true := by
  decide +kernel

theorem original_joined_graph_connected : (components (fixture true true true)).length = 1 := by
  decide +kernel

theorem portal_exposes_components :
    (components (dropRow (fixture true true true) portal)).map List.length = [3,3] := by decide +kernel

theorem joined_component_attempt_declines : componentAttempt (fixture true true true) = none := by
  let s := fixture true true true
  obtain ⟨ns,h⟩ := List.length_eq_one_iff.mp (show (components s).length = 1 from original_joined_graph_connected)
  have belongs (d : Domain) (hd : d ∈ s.1) : d.2 ∈ ns := by
    obtain ⟨ms,used,inside⟩ := row_covered hd
    have eq : ms = ns := by simpa [h] using used
    exact eq ▸ inside
  have option_belongs (a : Choice) (used : a ∈ options s.1) : a.1 ∈ ns := by
    obtain ⟨d,hd,found⟩ := List.mem_flatMap.mp used
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp found
    exact belongs d hd
  have pieceEq : piece s ns = s := by
    apply Prod.ext
    · exact List.filter_eq_self.mpr (fun d hd => List.contains_iff_mem.mpr (belongs d hd))
    · apply List.filter_eq_self.mpr
      intro edge he
      obtain ⟨a,ha,part⟩ := List.mem_flatMap.mp he
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp part
      exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr (option_belongs a ha),
        List.contains_iff_mem.mpr (option_belongs b (List.mem_filter.mp hb).1)⟩
  have noPivot : MatchingPivot.attempt s = none := single_global_pivot_declines true true true
  change componentAttempt s = none
  simp [componentAttempt,solveParts,h,pieceEq,noPivot,WideRelativeCompletion.Components.Answers.mergeAnswers]

theorem reused_catalogue_accepts :
    separatorAnswers (fixture true true true) portal = [some true,some true] := by decide +kernel

theorem reused_catalogue_refutes :
    separatorAnswers (fixture false true true) portal = [some false,some false] := by decide +kernel

theorem joined_entry_decides :
    attempt (fixture true true true) = some true ∧ attempt (fixture false true true) = some false := by
  have yes : separator (fixture true true true) portal = some true := by
    simp [separator,reused_catalogue_accepts,MatchingPivot.summarize]
  have no : separator (fixture false true true) portal = some false := by
    simp [separator,reused_catalogue_refutes,MatchingPivot.summarize]
  have live (left : Bool) : portal ∈ (fixture left true true).1 := by simp [fixture,vertices]
  exact ⟨attempt_of_separator (fixture_unique _ _ _) (live true) yes,
    attempt_of_separator (fixture_unique _ _ _) (live false) no⟩

theorem joined_comparison :
    Model (fixture true true true) ∧ ¬ Model (fixture false true true) :=
  ⟨(attempt_exact (fixture_unique _ _ _) joined_entry_decides.1).mp rfl,
    fun h => Bool.false_ne_true ((attempt_exact (fixture_unique _ _ _) joined_entry_decides.2).mpr h)⟩

theorem isolated_empty_row_refuted :
    componentAttempt ([([],12)],[]) = some false := by decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingComponents.Controls
