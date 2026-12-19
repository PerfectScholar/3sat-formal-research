import ResidualChoiceFrontierMajorityValueSplitTerminalCutBranchPadding
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPivotExamples
import ResidualChoiceFrontierMajorityValueSplitTerminalCutExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Branch

open Merge (Edges Arc Walk)
open SignedSharing (Form Triple)

private theorem spokes_core_empty (q : Query) (s t : Nat) (pins : q.2 = (s,t))
    (spokes : ∀ r ∈ q.1,r.2 = (s,t) ∧ r.1 ≠ s ∧ r.1 ≠ t) :
    (Pivot.core q).1 = [] := by
  let f := (Pivot.core q).1
  cases rows : f with
  | nil => exact rows
  | cons r rs =>
    have included : r ∈ f := by simp [rows]
    have pInfo := spokes r ((Pivot.core_sublist q).subset included)
    let p := r.1
    have named : p ∈ Pivot.names f := Pivot.mem_names.mpr ⟨r,included,by simp [p,Pivot.mentions]⟩
    have safe : Pivot.Universal (Pivot.incident f p) p := by
      intro b
      refine ⟨b s,fun row used => ?_⟩
      obtain ⟨present,atP⟩ := List.mem_filter.mp used
      obtain ⟨ends,_,_⟩ := spokes row ((Pivot.core_sublist q).subset present)
      have left : row.2.1 = s := congrArg Prod.fst ends
      have right : row.2.2 = t := congrArg Prod.snd ends
      have center : row.1 = p := by
        simpa only [left,right,show s ≠ p from pInfo.2.1.symm,show t ≠ p from pInfo.2.2.symm,
          or_false] using ((Pivot.mentions_exact ..).mp atP)
      left
      simp [Pivot.setBit,center,left,show s ≠ p from pInfo.2.1.symm]
    have accept : Pivot.eligible f q.2 p = true :=
      (Pivot.eligible_exact ..).mpr ⟨by simpa only [pins] using pInfo.2.1,
        by simpa only [pins] using pInfo.2.2,safe⟩
    have stuck := (Pivot.pick_none ..).mp (Pivot.core_closed q) p named
    change Pivot.eligible f q.2 p = false at stuck
    rw [stuck] at accept
    contradiction

private def mid (i : Nat) : Nat := Pivot.tag (i+2) 0

def paddedPaths (n : Nat) : Query := Pivot.pad (parallelPaths n)

theorem padded_paths_solved (n : Nat) : solve (paddedPaths n) = some true := by
  let q := core (paddedPaths n)
  have pins : q.2 = (0,8) := rfl
  have spokes (r : Triple) (used : r ∈ q.1) : r.2 = (0,8) ∧ r.1 ≠ 0 ∧ r.1 ≠ 8 := by
    obtain ⟨base,inBase,rfl⟩ := List.mem_map.mp (padded_core_only_original (parallelPaths n) used)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp inBase
    change (0,8) = (0,8) ∧ mid i ≠ 0 ∧ mid i ≠ 8
    have large : 8 < mid i := by dsimp [mid,Pivot.tag]; omega
    exact ⟨rfl,by omega,by omega⟩
  have empty := spokes_core_empty q 0 8 pins spokes
  have result : Pivot.core q = ([],0,8) := Prod.ext empty pins
  have ok : decide (([],0,8) : Query) = some true := by decide +kernel
  apply solve_after_core
  change Pivot.solve q = some true
  simp [Pivot.solve,result,ok]

private theorem padded_pathEdges {n i : Nat} (hi : i < n) :
    (0,mid i) ∈ support (paddedPaths n).1 ∧ (8,mid i) ∈ support (paddedPaths n).1 := by
  have source : (i+2,0,1) ∈ (parallelPaths n).1 := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have used : (mid i,0,8) ∈ (paddedPaths n).1 := by
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨_,source,rfl⟩
  have gt : 8 < mid i := by dsimp [mid,Pivot.tag]; omega
  have add {e : Nat × Nat} (known : e ∈ rowEdges (mid i,0,8)) (distinct : e.1 ≠ e.2) :
      e ∈ support (paddedPaths n).1 :=
    List.mem_dedup.mpr (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,used,known⟩,bne_iff_ne.mpr distinct⟩)
  have pos : 0 < mid i := by omega
  exact ⟨add (by simp [rowEdges,edge]) pos.ne,add
    (by simp [rowEdges,edge,min_eq_right gt.le,max_eq_left gt.le]) gt.ne⟩

theorem padded_paths_cut_lower {n : Nat} {marks : Edges} (good : Cut (paddedPaths n) marks) :
    n ≤ marks.length := by
  let select (i : Nat) := if ((0,mid i) : Nat × Nat) ∈ marks then (0,mid i) else (8,mid i)
  have selected (i : Nat) (hi : i < n) : select i ∈ marks := by
    unfold select
    split
    · assumption
    · rename_i leftMiss
      by_contra rightMiss
      obtain ⟨a,b⟩ := padded_pathEdges hi
      have e1 := mem_remove.mpr ⟨a,leftMiss⟩
      have e2 := mem_remove.mpr ⟨b,rightMiss⟩
      have path : Walk (remove (support (paddedPaths n).1) marks) 0 (mid i) :=
        Relation.ReflTransGen.single (.inl e1)
      exact good.2.2 (path.tail (.inr e2))
  have sndSelect (i : Nat) : (select i).2 = mid i := by unfold select; split <;> rfl
  have inject : Set.InjOn select (↑(Finset.range n) : Set Nat) := by
    intro i _ j _ eq
    have sndEq := congrArg Prod.snd eq
    rw [sndSelect,sndSelect] at sndEq
    dsimp [mid,Pivot.tag] at sndEq
    omega
  have count := Finset.card_le_card_of_injOn select (s := Finset.range n) (t := marks.toFinset)
    (fun i hi => List.mem_toFinset.mpr (selected i (Finset.mem_range.mp hi))) inject
  simpa only [Finset.card_range] using count.trans (List.toFinset_card_le marks)

theorem padded_paths_previous_declines {n : Nat} (large : 3 ≤ n) :
    Pivot.solve (paddedPaths n) = none := by
  let q := paddedPaths n
  let g := component (support q.1) q.2.1
  have no : finds q g = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨marks,candidate,accepted⟩ := List.any_eq_true.mp h
    obtain ⟨included,small⟩ := (candidates_exact g marks).mp candidate
    obtain ⟨safe,away⟩ := (tests_exact q g marks).mp accepted
    have cut : Cut q marks :=
      ⟨fun _ used => component_subset _ _ (included used),safe,fun route => away (root_walk.mp route)⟩
    have lower := padded_paths_cut_lower cut
    omega
  have outside : oneException g = false := by
    apply Bool.eq_false_iff.mpr
    intro cover
    have sat : Pinned q := (Pivot.pad_pinned _).mpr (parallelPaths_sat n)
    have found := finds_complete cover sat
    rw [no] at found
    contradiction
  have none : decide q = Option.none := by
    change decideView q g = Option.none
    simp [decideView,no,outside]
  change Pivot.solve q = Option.none
  have unchanged : Pivot.core q = q := Pivot.core_pad _
  simp [Pivot.solve,unchanged,none]

theorem positive_triangle_stays : core positiveTriangle = positiveTriangle := by decide +kernel

theorem negative_triangle_stays : core negativeTriangle = negativeTriangle := by decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Branch
