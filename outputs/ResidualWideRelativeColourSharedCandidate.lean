import ResidualWideRelativeSharedPivotCandidate
import ResidualWideRelativeColourPaddedPivotCut

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph adjacent)
open Entry.Exterior (Batch Ready Report)
open SharedPivot (phase pivotReport pairRequests sharedCandidateCount candidateBuildCount)
open SharedPivot.Condition (condition keep)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions)

set_option maxHeartbeats 1400000

theorem pivot_undisturbed_positive_order {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {r : Report}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hr : r ∈ batch.2)
    {v x : Nat} {b a : Names} (shape : DataAt code r.2.2 v b) (pivot : SameNames a x)
    (i : Color) (value : Bool) (away : v ≠ x) (unchanged : value = false ∨ adjacent g v x = false) :
    let switched := pivotReport batch (pivotKey code x i) value r
    switched.1 = r.1 ∧ switched.2.2 = r.2.1.filter r.2.2.contains := by
  dsimp only
  let n := pivotKey code x i
  have fixed {u : Nat} (hu : u ∈ b) : code u ≠ n := by
    obtain ⟨c,rfl⟩ := scope_mem.mp ((shape.1 _).mp hu)
    exact fun eq => away (key_eq.mp (code.injective eq)).1
  have full : r.1.filter (fun y => !([n].contains y)) = r.1 := by
    apply List.filter_eq_self.mpr
    intro y hy
    rw [report_scope ready hr shape] at hy
    obtain ⟨u,used,rfl⟩ := List.mem_map.mp hy
    simp [fixed used]
  have permits (c : Color) : PivotAllows g x i value v c := by
    refine ⟨fun eq => (away eq).elim,fun _ on edge => ?_⟩
    rcases unchanged with off | distant
    · simp [off] at on
    · simp [distant] at edge
  have stampKept (c : Color) : keep [n] (stampAt code b v c) = stampAt code b v c := by
    apply List.filter_eq_self.mpr
    intro l hl
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    simp [fixed hu]
  let feasible := ProjectedPins.viable (condition batch.1 [(n,value)])
  have kept : (r.2.1.filter feasible).filter r.2.2.contains = r.2.1.filter r.2.2.contains := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro p _
    by_cases positive : p ∈ r.2.2
    · have seen := List.contains_iff_mem.mpr positive
      obtain ⟨c,rfl⟩ := (shape.2 p).mp positive
      have yes := (pivot_choice_viable (code := code) good shape.1 pivot i c value).mpr (permits c)
      have viable : feasible (stampAt code b v c) = true := by
        change ProjectedPins.viable (condition batch.1 [(n,value)]) _ = true
        rw [reports.frame]
        exact yes
      simp only [seen,viable,Bool.and_self]
    · simp [positive]
  refine ⟨full,?_⟩
  change ((r.2.1.filter feasible).filter r.2.2.contains).map (keep [n]) = _
  rw [kept]
  calc
    _ = (r.2.1.filter r.2.2.contains).map id := by
      apply List.map_congr_left
      intro p used
      obtain ⟨c,rfl⟩ := (shape.2 p).mp (List.contains_iff_mem.mp (List.mem_filter.mp used).2)
      exact stampKept c
    _ = _ := List.map_id _

theorem phase_requests_same_positive {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {r : Report}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hr : r ∈ batch.2)
    {v x : Nat} {b a : Names} (shape : DataAt code r.2.2 v b) (pivot : SameNames a x)
    (i : Color) (away : v ≠ x) (distant : adjacent g v x = false) :
    samePositive (Entry.requestOf (pivotReport batch (pivotKey code x i) false r))
      (Entry.requestOf (pivotReport batch (pivotKey code x i) true r)) = true := by
  have left := pivot_undisturbed_positive_order good ready reports hr shape pivot i false away (Or.inl rfl)
  have right := pivot_undisturbed_positive_order good ready reports hr shape pivot i true away (Or.inr distant)
  apply decide_eq_true
  exact Prod.ext (left.1.trans right.1.symm) (congrArg (List.map Entry.word) (left.2.trans right.2.symm))

private theorem retained_word_bit {code : Nat ↪ Nat} {b : Names} {v n : Nat} (shape : SameNames b v)
    (choice j : Color) (stays : code (key v j) ≠ n) :
    SameScopeTrim.value ((b.map code).filter fun k => !([n].contains k))
      (Entry.word (keep [n] (stampAt code b v choice))) (code (key v j)) = (j == choice) := by
  let values (k : Nat) := k == code (key v choice)
  have old : stampAt code b v choice = Entry.Exterior.stamp (b.map code) values := by
    simp only [stampAt,Entry.Exterior.stamp,Clause.relabel,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro x _
    simp [values,one,code.injective.eq_iff]
  let ns := (b.map code).filter (fun k => !([n].contains k))
  have now : keep [n] (stampAt code b v choice) = Entry.Exterior.stamp ns values := by
    rw [old]
    simp only [keep,Entry.Exterior.stamp,List.filter_map,Function.comp_def,ns]
  have used : code (key v j) ∈ ns := List.mem_filter.mpr
    ⟨List.mem_map_of_mem ((shape _).mpr (in_scope v j)),by simp [stays]⟩
  have atIndex := List.getElem?_idxOf used
  change SameScopeTrim.value ns _ _ = _
  rw [now]
  simp only [SameScopeTrim.value,Entry.word,Entry.Exterior.stamp,List.map_map,List.getElem?_map,atIndex,
    Option.map_some,Option.getD_some,Function.comp_def]
  apply Bool.eq_iff_iff.mpr
  simp [values,code.injective.eq_iff,key_eq]

theorem phase_requests_same_positive_iff {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {r : Report}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hr : r ∈ batch.2)
    {v x : Nat} {b a : Names} (shape : DataAt code r.2.2 v b) (pivot : SameNames a x) (i : Color) :
    samePositive (Entry.requestOf (pivotReport batch (pivotKey code x i) false r))
      (Entry.requestOf (pivotReport batch (pivotKey code x i) true r)) = true ↔ v ≠ x ∧ adjacent g v x = false := by
  let n := pivotKey code x i
  let left := pivotReport batch n false r
  let right := pivotReport batch n true r
  refine ⟨fun yes => ?_,fun ⟨away,distant⟩ => phase_requests_same_positive good ready reports hr shape pivot i away distant⟩
  have equal : (Entry.requestOf left).1 = (Entry.requestOf right).1 := of_decide_eq_true yes
  have canLose (c : Color) (retained : code (key v c) ≠ n) (leftOK : PivotAllows g x i false v c)
      (rightBad : ¬ PivotAllows g x i true v c) : False := by
    let row := keep [n] (stampAt code b v c)
    have present : row ∈ left.2.2 := (pivot_positive_exact good ready reports hr shape pivot i false row).mpr ⟨c,leftOK,rfl⟩
    have word : Entry.word row ∈ (Entry.requestOf left).1.2 := List.mem_map_of_mem present
    rw [equal] at word
    obtain ⟨q,hq,match_⟩ := List.mem_map.mp word
    obtain ⟨d,allowed,rfl⟩ := (pivot_positive_exact good ready reports hr shape pivot i true q).mp hq
    let ns := (b.map code).filter (fun k => !([n].contains k))
    have l := retained_word_bit shape.1 c c retained
    have r := retained_word_bit shape.1 d c retained
    have equalBits : (c == d) = (c == c) := r.symm.trans ((congrArg (fun w => SameScopeTrim.value ns w (code (key v c))) match_).trans l)
    have same : c = d := by simpa using equalBits
    exact rightBad (same.symm ▸ allowed)
  have away : v ≠ x := by
    intro eq
    subst v
    obtain ⟨c,off⟩ : ∃ c : Color,c ≠ i := by
      by_cases h : (0 : Color) = i
      · exact ⟨1,by rw [← h]; decide⟩
      · exact ⟨0,h⟩
    refine canLose c (fun eq => off (key_eq.mp (code.injective eq)).2) ?_ ?_
    · exact pivot_allows_same.mpr (by simp [Ne.symm off])
    · exact fun h => off ((beq_iff_eq.mp (pivot_allows_same.mp h)).symm)
  refine ⟨away,Bool.eq_false_iff.mpr (fun edge => ?_)⟩
  exact canLose i (fun eq => away (key_eq.mp (code.injective eq)).1) (pivot_allows_other_false away)
    (fun h => (pivot_allows_other_true away).mp h edge rfl)

def requestedPair (batch : Batch) (n : Nat) (r : Report) : Request × Request :=
  (Entry.requestOf (pivotReport batch n false r),Entry.requestOf (pivotReport batch n true r))

theorem phase_requests_list {batch : Batch} (ready : Ready batch) (n : Nat) :
    pairRequests (phase batch n false,phase batch n true) = batch.2.map (requestedPair batch n) := by
  unfold pairRequests
  dsimp only
  rw [SharedPivot.pivot_reports_are_mapped ready,SharedPivot.pivot_reports_are_mapped ready]
  generalize batch.2 = rs
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [requestedPair,ih]

private theorem count_by_distinct_owners {α β : Type} [DecidableEq α] {xs : List α} {ys : List β}
    {owns : α → β → Prop} (unique : xs.Nodup) (exists_ : ∀ x ∈ xs,∃ y ∈ ys,owns x y)
    (once : ∀ {x z y},owns x y → owns z y → x = z) : xs.length ≤ ys.length := by
  classical
  by_cases empty : xs = []
  · simp [empty]
  obtain ⟨seed,used⟩ := List.exists_mem_of_ne_nil _ empty
  let output (x : α) := if hx : x ∈ xs then (exists_ x hx).choose else (exists_ seed used).choose
  have found (x : α) (hx : x ∈ xs) : output x ∈ ys ∧ owns x (output x) := by
    simpa only [output,dite_eq_left hx] using (exists_ x hx).choose_spec
  have inj (x : α) (hx : x ∈ xs) (z : α) (hz : z ∈ xs) (same : output x = output z) : x = z :=
    once (found x hx).2 (same.symm ▸ (found z hz).2)
  have count := (unique.map_on inj).length_le_of_subset (l₂ := ys) (fun y hy => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (found x hx).1)
  simpa only [List.length_map] using count

theorem unaffected_reports_share {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {x : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (hx : x ∈ g.1) (i : Color) :
    (unaffected g x true).length ≤ sharedCandidateCount
      (pairRequests (phase batch (pivotKey code x i) false,phase batch (pivotKey code x i) true)) := by
  classical
  let n := pivotKey code x i
  let vertices := unaffected g x true
  let share (r : Report) := samePositive (requestedPair batch n r).1 (requestedPair batch n r).2
  obtain ⟨_,_,_,pivot⟩ := reports.covers x hx
  have witness (v : Nat) (hv : v ∈ vertices) : ∃ r ∈ batch.2.filter share,∃ b,DataAt code r.2.2 v b := by
    obtain ⟨present,away,unchanged⟩ := mem_unaffected.mp hv
    have distant : adjacent g v x = false := unchanged.resolve_left (by decide)
    obtain ⟨d,hd,b,data⟩ := reports.covers v present
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp hd
    have shape : DataAt code r.2.2 v b := eq.symm ▸ data
    have match_ := phase_requests_same_positive good ready reports hr shape pivot.1 i away distant
    exact ⟨r,List.mem_filter.mpr ⟨hr,match_⟩,b,shape⟩
  have unique : vertices.Nodup := good.vertices_unique.filter _
  have count := count_by_distinct_owners unique witness (fun ⟨_,a⟩ ⟨_,b⟩ => data_at_owner a b)
  rw [phase_requests_list ready]
  simpa only [sharedCandidateCount,List.filter_map,List.length_map,Function.comp_def] using count

private theorem unaffected_component_subset {code : Nat ↪ Nat} {g : Graph} {f : CNF Nat} {ns : Names}
    (scaffold : ColourScaffold code g f) (part : ns ∈ regions f) (x : Nat) :
    unaffected (componentGraph code g ns) x true ⊆ unaffected g x true := by
  intro v hv
  obtain ⟨live,apart,ok⟩ := mem_unaffected.mp hv
  have edge := component_preserves_neighbours scaffold part (v := x) live
  rw [edge] at ok
  have base : v ∈ g.1 := (List.mem_filter.mp live).1
  exact mem_unaffected.mpr ⟨base,apart,ok⟩

private theorem padded_region_sharing_bound {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {ns : Names}
    (good : Frame (padded g)) (ready : Ready batch) (reports : ReportsAt code (padded g) batch)
    (part : ns ∈ regions (Components.scaffold batch)) {x : Nat} (hx : x ∈ (padded g).1) (i : Color) :
    (componentGraph code (padded g) ns).1.length ≤ 6 * (sharedCandidateCount
      (pairRequests (phase batch (pivotKey code x i) false,phase batch (pivotKey code x i) true)) + 1) := by
  let body := componentGraph code (padded g) ns
  have shape := scaffold_colour_data good ready reports
  have geometry := padded_component_unaffected_lower shape part good.vertices_unique x true
  have sub := unaffected_component_subset shape part x
  have distinct : (unaffected body x true).Nodup := (good.vertices_unique.filter _).filter _
  have kept := (distinct.length_le_of_subset sub).trans (unaffected_reports_share good ready reports hx i)
  exact geometry.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ kept))

namespace CNFInput

open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

theorem observed_candidate_sharing_unbounded (f : CNF Nat) {n : Nat} (available : n ∈ SharedPivot.names (observedRaw f)) :
    let reqs := pairRequests (phase (observedRaw f) n false,phase (observedRaw f) n true)
    (SharedPivot.forPivot (observedRaw f) n).isSome = true ∧
      f.numVars ≤ 6 * (sharedCandidateCount reqs + 1) ∧
      candidateBuildCount reqs + sharedCandidateCount reqs = 2 * reqs.length := by
  dsimp only
  have hit := observed_raw_hit f
  rw [compiled_attack_hit] at hit
  have good := attack_graph_frame f
  have ready := (LocalRank.Tables.collect_spec hit).1
  have reports := raw_collected_reports good hit
  obtain ⟨x,hx,i,rfl⟩ := pivot_names_are_vertices good ready reports available
  obtain ⟨ns,part,large⟩ := observed_has_large_component f
  have assembled : (Entry.assemble (observedRaw f)).isSome = true :=
    Option.isSome_iff_exists.mpr (colour_assemble_total good ready reports)
  exact ⟨SharedPivot.all_pivots_total ready assembled _,large.trans (padded_region_sharing_bound good ready reports part hx i),
    SharedPivot.candidate_build_count _⟩

end CNFInput

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
