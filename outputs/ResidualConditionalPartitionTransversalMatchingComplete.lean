import ResidualConditionalPartitionTransversalIncidence

/-! Every returned index is an actual incidence edge, and a maximum
matching decodes to a transversal whenever any transversal exists. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal

open Cslib.Complexity.BipartitePerfectMatching (maximumMatching edgeSet mem_edgeSet
  lt_of_mem_maximumMatching isMaxMatching_maximumMatching)
open Cslib.Algorithms.Lean.MaxFlow (IsMatching IsMaxMatching matchedLeft matchedRight
  mem_matchedLeft mem_matchedRight card_matchedLeft card_matchedRight
  hasPerfectMatching_iff_exists_matching_card)
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query)

set_option maxRecDepth 9000
set_option maxHeartbeats 2700000

abbrev selectedEdges (s : Switch) :=
  maximumMatching (matrix (incidence s)) (blockCount s)

abbrev selectedMatching (s : Switch) :=
  edgeSet (blockCount s) (selectedEdges s)

theorem selected_maximum (s : Switch) : IsMaxMatching (blockGraph s) (selectedMatching s) :=
  isMaxMatching_maximumMatching ..

private theorem representative_tags {s : Switch} (same : (axis s true).length = blockCount s)
    {e : Nat × Nat} (used : e ∈ selectedEdges s) :
    let u := representative (incidence s,e)
    u ∈ names s ∧ tagAt s false u = axisValue s false e.1 ∧
      tagAt s true u = axisValue s true e.2 := by
  have below := lt_of_mem_maximumMatching used
  let i : Fin (blockCount s) := ⟨e.1,below.1⟩
  let j : Fin (blockCount s) := ⟨e.2,below.2⟩
  have good := (selected_maximum s).1.1 (i,j) (mem_edgeSet.mpr used)
  rw [blockGraph_eval s same i j] at good
  change (edgeAt ((incidence s).1,axisValue s false e.1,axisValue s true e.2)).isSome = true at good
  cases hit : edgeAt ((incidence s).1,axisValue s false e.1,axisValue s true e.2) with
  | none => simp [hit] at good
  | some u =>
    have eq : representative (incidence s,e) = u := by
      change (edgeAt ((incidence s).1,axisValue s false e.1,axisValue s true e.2)).getD 0 = u
      rw [hit]
      rfl
    dsimp only
    rw [eq]
    exact edgeAt_exact hit

private theorem matched_pair_unique (s : Switch) {e f : Nat × Nat}
    (eh : e ∈ selectedEdges s) (fh : f ∈ selectedEdges s)
    (same : e.1 = f.1 ∨ e.2 = f.2) : e = f := by
  let matchLaw := (selected_maximum s).1
  have eb := lt_of_mem_maximumMatching eh
  have fb := lt_of_mem_maximumMatching fh
  let i : Fin (blockCount s) := ⟨e.1,eb.1⟩
  let j : Fin (blockCount s) := ⟨e.2,eb.2⟩
  let k : Fin (blockCount s) := ⟨f.1,fb.1⟩
  let l : Fin (blockCount s) := ⟨f.2,fb.2⟩
  have eIn : (i,j) ∈ selectedMatching s := mem_edgeSet.mpr eh
  have fIn : (k,l) ∈ selectedMatching s := mem_edgeSet.mpr fh
  rcases same with left | right
  · have atL : i = k := Fin.ext left
    rw [← atL] at fIn
    exact Prod.ext left (congrArg Fin.val (matchLaw.2.1 i j l eIn fIn))
  · have atR : j = l := Fin.ext right
    rw [← atR] at fIn
    exact Prod.ext (congrArg Fin.val (matchLaw.2.2 i k j eIn fIn)) right

private theorem proposed_valid {s : Switch} (same : (axis s true).length = blockCount s)
    (full : (selectedMatching s).card = blockCount s) : Valid s (proposed (incidence s)) := by
  let matchLaw := (selected_maximum s).1
  have leftAll : matchedLeft (selectedMatching s) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [card_matchedLeft matchLaw,full,Fintype.card_fin]
  have rightAll : matchedRight (selectedMatching s) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [card_matchedRight matchLaw,full,Fintype.card_fin]
  have tagLeft (t : Tag) (appears : t ∈ axis s false) :
      ∃ u ∈ proposed (incidence s),tagAt s false u = t := by
    let i : Fin (blockCount s) := ⟨(axis s false).idxOf t,List.idxOf_lt_length_iff.mpr appears⟩
    have known : i ∈ matchedLeft (selectedMatching s) := by rw [leftAll]; exact Finset.mem_univ i
    obtain ⟨j,present⟩ := mem_matchedLeft.mp known
    let e : Nat × Nat := (i,j)
    have used : e ∈ selectedEdges s := mem_edgeSet.mp present
    have value : axisValue s false i = t := List.getD_idxOf appears (false,0)
    exact ⟨representative (incidence s,e),List.mem_map_of_mem used,
      (representative_tags same used).2.1.trans value⟩
  have tagRight (t : Tag) (appears : t ∈ axis s true) :
      ∃ u ∈ proposed (incidence s),tagAt s true u = t := by
    let j : Fin (blockCount s) := ⟨(axis s true).idxOf t,
      (List.idxOf_lt_length_iff.mpr appears).trans_le (Nat.le_of_eq same)⟩
    have known : j ∈ matchedRight (selectedMatching s) := by rw [rightAll]; exact Finset.mem_univ j
    obtain ⟨i,present⟩ := mem_matchedRight.mp known
    let e : Nat × Nat := (i,j)
    have used : e ∈ selectedEdges s := mem_edgeSet.mp present
    have value : axisValue s true j = t := List.getD_idxOf appears (false,0)
    exact ⟨representative (incidence s,e),List.mem_map_of_mem used,
      (representative_tags same used).2.2.trans value⟩
  refine ⟨?_,?_,?_⟩
  · intro u haveU
    obtain ⟨e,used,rfl⟩ := List.mem_map.mp haveU
    exact (representative_tags same used).1
  · intro b u on
    have present : tagAt s b u ∈ axis s b := mem_axis.mpr ⟨u,on,rfl⟩
    cases b
    · exact tagLeft _ present
    · exact tagRight _ present
  · intro b u v hu hv tie
    obtain ⟨e,eu,rfl⟩ := List.mem_map.mp hu
    obtain ⟨f,fv,rfl⟩ := List.mem_map.mp hv
    have euTags := representative_tags same eu
    have fvTags := representative_tags same fv
    have euBound := lt_of_mem_maximumMatching eu
    have fvBound := lt_of_mem_maximumMatching fv
    have coordinate : e.1 = f.1 ∨ e.2 = f.2 := by
      cases b
      · exact .inl (axisValue_injective (s := s) (b := false) euBound.1 fvBound.1
          (euTags.2.1.symm.trans (tie.trans fvTags.2.1)))
      · exact .inr (axisValue_injective (s := s) (b := true) (same.symm ▸ euBound.2) (same.symm ▸ fvBound.2)
          (euTags.2.2.symm.trans (tie.trans fvTags.2.2)))
    exact congrArg (fun q => representative (incidence s,q)) (matched_pair_unique s eu fv coordinate)

private theorem maximum_is_full {s : Switch}
    (witness : ∃ M : Finset (Fin (blockCount s) × Fin (blockCount s)),
      IsMatching (blockGraph s) M ∧ M.card = blockCount s) :
    (selectedMatching s).card = blockCount s := by
  obtain ⟨M,valid,size⟩ := witness
  have best := selected_maximum s
  apply Nat.le_antisymm (best.1.card_le_card_left.trans_eq (Fintype.card_fin _))
  calc
    blockCount s = M.card := size.symm
    _ ≤ (selectedMatching s).card := best.2 M valid

theorem valid_iff_perfect_incidence (s : Switch) :
    (∃ ks : Keys,Valid s ks) ↔ (axis s true).length = blockCount s ∧
      Cslib.Circuits.BipartiteMatching.HasPerfectMatching (blockGraph s) := by
  rw [hasPerfectMatching_iff_exists_matching_card,Fintype.card_fin]
  exact ⟨fun ⟨_,ok⟩ => ⟨balanced_axis_sizes ok,reference_matching ok⟩,
    fun ⟨same,witness⟩ => ⟨_,proposed_valid same (maximum_is_full witness)⟩⟩

theorem discover_complete (s : Switch) :
    (discover s).isSome = true ↔ ∃ ks : Keys, Valid s ks := by
  constructor
  · intro h
    cases found : discover s with
    | none => simp [found] at h
    | some ks => exact ⟨ks,discover_sound found⟩
  · rintro ⟨ks,ok⟩
    have eq := balanced_axis_sizes ok
    have good := (check_exact ..).mpr (proposed_valid eq (maximum_is_full (reference_matching ok)))
    have same : ((incidence s).2.1.length == (incidence s).2.2.length) = true :=
      beq_iff_eq.mpr eq.symm
    simp [discover,same,good]

theorem discover_none_iff (s : Switch) :
    discover s = none ↔ ¬ ∃ ks : Keys,ks ⊆ names s ∧ FreeProjection s ks := by
  have condition : (∃ ks : Keys,Valid s ks) ↔ ∃ ks : Keys,ks ⊆ names s ∧ FreeProjection s ks := by
    exact ⟨fun ⟨ks,ok⟩ => ⟨ks,ok.1,unique_lift ok⟩,
      fun ⟨ks,keep,free⟩ => ⟨ks,(free_projection_iff keep).mp free⟩⟩
  rw [← condition,← discover_complete]
  cases found : discover s <;> simp

theorem projectAt_complete (p : Query × Nat) :
    (projectAt p).isSome = true ↔ ∃ s : Switch,Recovery.recoverAt p = some s ∧
      ∃ ks : Keys,ks ⊆ names s ∧ FreeProjection s ks := by
  cases got : Recovery.recoverAt p with
  | none => simp [projectAt,got]
  | some s =>
    simp only [projectAt,got]
    change ((discover s).map (fun ks => images s ks p.1.2)).isSome = true ↔
      ∃ t : Switch,some s = some t ∧ ∃ ks : Keys,ks ⊆ names t ∧ FreeProjection t ks
    rw [Option.isSome_map,discover_complete]
    constructor
    · rintro ⟨ks,h⟩
      exact ⟨s,rfl,ks,h.1,unique_lift h⟩
    · rintro ⟨t,eq,ks,keep,free⟩
      obtain rfl := Option.some.inj eq
      exact ⟨ks,(free_projection_iff keep).mp free⟩

end CanonicalResidual.ConditionalPartitionParity.Transversal
