import ResidualPairClauseCycleRegions
import ResidualLinearPacketCyclePairRecognition

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)

set_option maxHeartbeats 2400000

theorem path_has_frame {bs : List ClauseBlock} (nd : (allEdges (menus bs)).Nodup)
    {e d : Edge} (used : e ∈ allEdges (menus bs))
    (onPath : d ∈ Fundamental.path (greedyTree (allEdges (menus bs))) e) : frame d = frame e := by
  let es := allEdges (menus bs)
  let tree := greedyTree es
  let region := regionEdges tree (frame e)
  let retract (v : Nat) := if v/8 = frame e then v else e.1
  have basis : Spanning es tree := greedyTree_spans nd
  have same := edge_has_single_frame used
  have ends : retract e.1 = e.1 ∧ retract e.2 = e.2 := by
    simp [retract,frame,same]
  have confined : Fundamental.path tree e ⊆ region := by
    apply Fundamental.path_local_of_retract basis.forest (forest_nodup basis.forest)
      (basis.path e used) (fun _ h => (List.mem_filter.mp h).1) retract ends
    intro x hx
    have owned := edge_has_single_frame (basis.subset.subset hx)
    by_cases near : x.1/8 = frame e
    · have other : x.2/8 = frame e := owned.symm.trans near
      exact Or.inr (by simpa only [retract,near,other,ite_true,Prod.eta] using
        (List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr near⟩ : x ∈ region))
    · have other : x.2/8 ≠ frame e := fun h => near (owned.trans h)
      exact Or.inl (by simp [retract,near,other])
  exact beq_iff_eq.mp (List.mem_filter.mp (confined onPath)).2

private theorem row_frame {bs : List ClauseBlock} (nd : (allEdges (menus bs)).Nodup)
    {e : Edge} (used : e ∈ allEdges (menus bs)) {k : Nat}
    (member : k ∈ (Fundamental.row (greedyTree (allEdges (menus bs))) e).vars) :
    ∃ d, Fundamental.key d = k ∧ frame d = frame e := by
  change k ∈ Fundamental.key e :: (Fundamental.path (greedyTree (allEdges (menus bs))) e).map
    Fundamental.key at member
  rcases List.mem_cons.mp member with rfl | tail
  · exact ⟨e,rfl,rfl⟩
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp tail
    exact ⟨d,rfl,path_has_frame nd used hd⟩

theorem overlapping_chords_same_frame {bs : List ClauseBlock} (nd : (allEdges (menus bs)).Nodup)
    {e d : Edge} (he : e ∈ allEdges (menus bs)) (hd : d ∈ allEdges (menus bs)) {k : Nat}
    (left : k ∈ (Fundamental.row (greedyTree (allEdges (menus bs))) e).vars)
    (right : k ∈ (Fundamental.row (greedyTree (allEdges (menus bs))) d).vars) : frame e = frame d := by
  obtain ⟨a,ak,ae⟩ := row_frame nd he left
  obtain ⟨b,bk,bd⟩ := row_frame nd hd right
  have eq := Fundamental.key_injective (ak.trans bk.symm)
  exact ae.symm.trans ((congrArg frame eq).trans bd)

def ChordLimit (ms : Menus) : Prop := ∀ i,
  (regionEdges (Fundamental.chords (allEdges ms) (greedyTree (allEdges ms))) i).length ≤ 2

private theorem edge_at_row {bs : List ClauseBlock} {r : IndexedRow}
    (used : r ∈ (Batch.fullBoard (menus bs)).zipIdx) :
    ∃ e, (Fundamental.chords (allEdges (menus bs)) (greedyTree (allEdges (menus bs))))[r.2]? = some e ∧
      r.1 = Fundamental.row (greedyTree (allEdges (menus bs))) e := by
  have h := List.mk_mem_zipIdx_iff_getElem?.mp used
  change ((Fundamental.chords (allEdges (menus bs)) (greedyTree (allEdges (menus bs)))).map
    (Fundamental.row (greedyTree (allEdges (menus bs)))))[r.2]? = some r.1 at h
  rw [List.getElem?_map] at h
  obtain ⟨e,he,eq⟩ := Option.map_eq_some_iff.mp h
  exact ⟨e,he,eq.symm⟩

theorem recognition_of_chord_limit {bs : List ClauseBlock} (nd : (allEdges (menus bs)).Nodup)
    (limit : ChordLimit (menus bs)) :
    layoutCheck (Batch.fullBoard (menus bs)) (blocksFor (Batch.fullBoard (menus bs))) = true := by
  apply recognition_of_oneNeighbor
  intro p hp q hq r hr left right
  let cs := Fundamental.chords (allEdges (menus bs)) (greedyTree (allEdges (menus bs)))
  have distinct : cs.Nodup := nd.filter _
  obtain ⟨a,ha,pa⟩ := edge_at_row hp
  obtain ⟨b,hb,qb⟩ := edge_at_row hq
  obtain ⟨c,hc,rc⟩ := edge_at_row hr
  rw [touches_exact,pa,qb] at left
  rw [touches_exact,pa,rc] at right
  obtain ⟨diffL,k,ak,bk⟩ := left
  obtain ⟨diffR,j,aj,cj⟩ := right
  have bare {i : Nat} {e : Edge} (h : cs[i]? = some e) : e ∈ allEdges (menus bs) :=
    (List.mem_filter.mp (List.mem_of_getElem? h)).1
  have ba : frame b = frame a := (overlapping_chords_same_frame nd (bare ha) (bare hb) ak bk).symm
  have ca : frame c = frame a := (overlapping_chords_same_frame nd (bare ha) (bare hc) aj cj).symm
  have neq {i j : Nat} {e d : Edge} (h : cs[i]? = some e) (g : cs[j]? = some d) (diff : i ≠ j) : e ≠ d := by
    intro same
    have eq := (List.getElem?_eq_some_iff.mp h).1
    exact diff ((distinct.getElem?_inj eq).mp (h.trans ((congrArg some same).trans g.symm)))
  have ab := neq ha hb diffL
  have ac := neq ha hc diffR
  have atMost := limit (frame a)
  have bc : b = c := by
    by_contra different
    have three : ([a,b,c] : List Edge).Nodup := by simp [ab,ac,different]
    have included : [a,b,c] ⊆ regionEdges cs (frame a) := by
      intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl
      · exact List.mem_filter.mpr ⟨List.mem_of_getElem? ha,beq_self_eq_true _⟩
      · exact List.mem_filter.mpr ⟨List.mem_of_getElem? hb,beq_iff_eq.mpr ba⟩
      · exact List.mem_filter.mpr ⟨List.mem_of_getElem? hc,beq_iff_eq.mpr ca⟩
    have lower := (List.subperm_of_subset three included).length_le
    change 3 ≤ (regionEdges cs (frame a)).length at lower
    change (regionEdges cs (frame a)).length ≤ 2 at atMost
    omega
  exact Prod.ext (qb.trans ((congrArg (Fundamental.row _) bc).trans rc.symm))
    ((distinct.getElem?_inj (List.getElem?_eq_some_iff.mp hb).1).mp
      (hb.trans ((congrArg some bc).trans hc.symm)))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Graph
