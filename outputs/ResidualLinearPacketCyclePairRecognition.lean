import ResidualLinearPacketCyclePairDecision

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)

set_option maxHeartbeats 2000000

def OneNeighbor (rs : List IndexedRow) : Prop :=
  ∀ p ∈ rs, ∀ q ∈ rs, ∀ r ∈ rs, touches p q = true → touches p r = true → q = r

theorem touches_exact (p q : IndexedRow) : touches p q = true ↔
    p.2 ≠ q.2 ∧ ∃ v ∈ p.1.vars, v ∈ q.1.vars := by
  simp [touches,List.any_eq_true]

private theorem touches_symm {p q : IndexedRow} (h : touches p q = true) : touches q p = true := by
  obtain ⟨ne,v,hp,hq⟩ := (touches_exact _ _).mp h
  exact (touches_exact _ _).mpr ⟨Ne.symm ne,v,hq,hp⟩

private theorem find_partner {rs : List IndexedRow} (degree : OneNeighbor rs) {p q : IndexedRow}
    (hp : p ∈ rs) (hq : q ∈ rs) (link : touches p q = true) : rs.find? (touches p) = some q := by
  cases h : rs.find? (touches p) with
  | none => exact ((List.find?_eq_none.mp h q hq) link).elim
  | some r =>
    have eq := degree p hp r (List.mem_of_find?_eq_some h) q hq (List.find?_some h) link
    exact congrArg some eq

private def firstOf (rs : List IndexedRow) (p : IndexedRow) : IndexedRow :=
  (rs.find? (touches p)).elim p (fun q => if p.2 < q.2 then p else q)

private theorem same_first {rs : List IndexedRow} (degree : OneNeighbor rs) {p q : IndexedRow}
    (hp : p ∈ rs) (hq : q ∈ rs) (link : touches p q = true) : firstOf rs p = firstOf rs q := by
  have ne := ((touches_exact _ _).mp link).1
  have a := find_partner degree hp hq link
  have b := find_partner degree hq hp (touches_symm link)
  by_cases order : p.2 < q.2
  · simp [firstOf,a,b,order,show ¬q.2 < p.2 by omega]
  · simp [firstOf,a,b,order,show q.2 < p.2 by omega]

private theorem emitted_origin {rs : List IndexedRow} (degree : OneNeighbor rs) {p : IndexedRow}
    (hp : p ∈ rs) {b : Block} (found : emit rs p = some b) {r : Eqn} (here : r ∈ originals b) :
    ∃ q ∈ rs, q.1 = r ∧ firstOf rs q = p := by
  unfold emit at found
  cases h : rs.find? (touches p) with
  | none =>
    rw [h] at found
    cases found
    have eq : r = p.1 := by simpa [originals] using here
    exact ⟨p,hp,eq.symm,by simp [firstOf,h]⟩
  | some q =>
    simp only [h] at found
    split at found
    · next lt =>
      cases found
      have firstP : firstOf rs p = p := by simp [firstOf,h,lt]
      have hq := List.mem_of_find?_eq_some h
      have link := List.find?_some h
      simp only [originals,Option.toList_some,List.mem_cons,List.not_mem_nil,or_false] at here
      rcases here with eq | eq
      · exact ⟨p,hp,eq.symm,firstP⟩
      · exact ⟨q,hq,eq.symm,(same_first degree hp hq link).symm.trans firstP⟩
    · cases found

private theorem source_emitted {rs : List IndexedRow} (degree : OneNeighbor rs) {p : IndexedRow}
    (hp : p ∈ rs) : ∃ b ∈ rs.filterMap (emit rs), p.1 ∈ originals b := by
  cases h : rs.find? (touches p) with
  | none => exact ⟨(p.1,none),List.mem_filterMap.mpr ⟨p,hp,by simp [emit,h]⟩,List.mem_cons_self⟩
  | some q =>
    have hq := List.mem_of_find?_eq_some h
    have link := List.find?_some h
    have ne := ((touches_exact _ _).mp link).1
    by_cases lt : p.2 < q.2
    · exact ⟨(p.1,some q.1),List.mem_filterMap.mpr ⟨p,hp,by simp [emit,h,lt]⟩,List.mem_cons_self⟩
    · have back := find_partner degree hq hp (touches_symm link)
      have gt : q.2 < p.2 := by omega
      exact ⟨(q.1,some p.1),List.mem_filterMap.mpr ⟨q,hq,by simp [emit,back,gt]⟩,by simp [originals]⟩

theorem layout_of_oneNeighbor (rows : Equations) (degree : OneNeighbor rows.zipIdx) :
    Layout rows (blocksFor rows) := by
  constructor
  · intro r
    constructor
    · intro used
      obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp used
      obtain ⟨p,hp,found⟩ := List.mem_filterMap.mp hb
      obtain ⟨q,hq,rfl,_⟩ := emitted_origin degree hp found hr
      exact List.fst_mem_of_mem_zipIdx hq
    · intro used
      obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp used
      have hp : (r,i) ∈ rows.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr pos
      exact List.mem_flatMap.mpr (source_emitted degree hp)
  · unfold blocksFor
    rw [List.pairwise_filterMap]
    have nd : rows.zipIdx.Pairwise (fun p q => p.2 ≠ q.2) := by
      simpa only [List.Nodup,List.pairwise_map] using List.nodup_zipIdx_map_snd rows
    apply nd.imp_of_mem
    intro p q hp hq different b hpick c qpick
    apply List.disjoint_left.mpr
    intro v left right
    obtain ⟨x,hx,hv⟩ := List.mem_flatMap.mp left
    obtain ⟨y,hy,hw⟩ := List.mem_flatMap.mp right
    obtain ⟨u,hu,rfl,up⟩ := emitted_origin degree hp hpick hx
    obtain ⟨w,hw',rfl,wq⟩ := emitted_origin degree hq qpick hy
    have same : firstOf rows.zipIdx u = firstOf rows.zipIdx w := by
      by_cases eq : u.2 = w.2
      · have sameRow : u = w := by
          obtain ⟨r,i⟩ := u
          obtain ⟨s,j⟩ := w
          change i = j at eq
          subst j
          exact congrArg (fun c => (c,i)) (Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp hu).symm.trans
            (List.mk_mem_zipIdx_iff_getElem?.mp hw')))
        rw [sameRow]
      · exact same_first degree hu hw' ((touches_exact _ _).mpr ⟨eq,v,hv,hw⟩)
    exact different (congrArg Prod.snd (up.symm.trans (same.trans wq)))

theorem recognition_of_oneNeighbor (rows : Equations) (degree : OneNeighbor rows.zipIdx) :
    layoutCheck rows (blocksFor rows) = true := layoutCheck_exact.mpr (layout_of_oneNeighbor rows degree)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch
