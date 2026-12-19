import ResidualLinearPacketSyndromeWedgePairFusion
import ResidualLinearPacketSyndromeWedgeClosureNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion

open Cslib.Logic.PL Cslib.Complexity
open Contraction (Table)

set_option maxHeartbeats 2000000
set_option maxRecDepth 11000

private theorem collapse_none_iff (r : Row) : collapse r = none ↔ (vertices r).Nodup := by
  have test : ¬(collapse r).isSome ↔ collapse r = none := Option.not_isSome_iff_eq_none
  rw [← test,collapse_detects]
  simp [collision,vertices,frame,wedgeNames,not_or,List.nodup_cons,and_assoc]

private theorem pin_distinct {a b : Tag} {pin : Pin} (hit : fuse a b = some pin)
    (nd : (wedgeNames a.1).Nodup) : pin.1.1 ≠ pin.1.2 := by
  have distinct : a.1.1 ≠ a.1.2.1 ∧ a.1.1 ≠ a.1.2.2 ∧ a.1.2.1 ≠ a.1.2.2 := by
    simpa [wedgeNames,List.nodup_cons,not_or,and_assoc] using nd
  unfold fuse at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    unfold newPin
    split
    · exact distinct.1
    · split
      · exact distinct.2.1
      · exact distinct.2.2
  · contradiction

private theorem term_supported {q : Query} {w : Wedge} (hw : w ∈ q.2)
    {v : Nat} (hv : v ∈ wedgeNames w) : v ∈ names q :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,hw,hv⟩)

private theorem graph_extends (q : Query) (extra : Board) {x y : Nat}
    (h : Linked (Contraction.graph q.1) x y) :
    Linked (Contraction.graph (q.1 ++ extra)) x y :=
  Relation.EqvGen.mono (fun _ _ used => by
    obtain ⟨e,old,edge⟩ := List.mem_map.mp used
    exact List.mem_map.mpr ⟨e,List.mem_append_left _ old,edge⟩) _ _ h

private theorem roots_list (ps : Table) (w : Wedge) :
    vertices (signature ps w) =
      (wedgeNames w).map (fun v => (Contraction.lookup ps v).1) := rfl

private theorem read_root {ns : List Nat} {pins : Board} {v : Nat} (used : v ∈ ns) :
    Linked (Contraction.graph pins) v (Contraction.lookup (Contraction.table ns pins) v).1 := by
  rw [Contraction.table_read used,Contraction.data]
  exact Contraction.rep_linked ns (Contraction.graph pins) v

private theorem roots_join {q : Query} {w : Wedge} {e : Pin} {extra : Board} (used : w ∈ q.2)
    (added : e ∈ extra) (apart : e.1.1 ≠ e.1.2)
    (known₁ : e.1.1 ∈ vertices (signature (Contraction.table (names q) q.1) w))
    (known₂ : e.1.2 ∈ vertices (signature (Contraction.table (names q) q.1) w)) :
    collapse (signature (Contraction.table (names (q.1 ++ extra,q.2)) (q.1 ++ extra)) w) ≠ none := by
  let ps := Contraction.table (names q) q.1
  let nextQuery : Query := (q.1 ++ extra,q.2)
  rw [roots_list] at known₁ known₂
  obtain ⟨u,hu,readU⟩ := List.mem_map.mp known₁
  obtain ⟨v,hv,readV⟩ := List.mem_map.mp known₂
  have uv : u ≠ v := by
    intro equal
    exact apart (readU.symm.trans (equal ▸ readV))
  have far : Linked (Contraction.graph nextQuery.1) e.1.1 e.1.2 :=
    Relation.EqvGen.rel _ _ (List.mem_map_of_mem (f := Prod.fst) (List.mem_append_right q.1 added))
  have left : Linked (Contraction.graph nextQuery.1) u e.1.1 := by
    have l := read_root (pins := q.1) (term_supported used hu)
    rw [readU] at l
    exact graph_extends q extra l
  have right : Linked (Contraction.graph nextQuery.1) v e.1.2 := by
    have r := read_root (pins := q.1) (term_supported used hv)
    rw [readV] at r
    exact graph_extends q extra r
  have link : Linked (Contraction.graph nextQuery.1) u v :=
    Relation.EqvGen.trans _ _ _ left (Relation.EqvGen.trans _ _ _ far (Relation.EqvGen.symm _ _ right))
  have endU := term_supported (q := nextQuery) used hu
  have endV := term_supported (q := nextQuery) used hv
  let next := Contraction.table (names nextQuery) nextQuery.1
  have same : (Contraction.lookup next u).1 = (Contraction.lookup next v).1 := by
    dsimp only [next]
    rw [Contraction.table_read endU,Contraction.table_read endV]
    exact Contraction.rep_eq_of_linked endU link
  intro stuck
  have unique := (collapse_none_iff _).mp stuck
  rw [roots_list] at unique
  exact uv (List.inj_on_of_nodup_map unique hu hv same)

theorem selected_collapses_two {q : Query} (stable : Feedback.step q = q) {e : Pin} {extra : Board}
    (learned : e ∈ learn q) (added : e ∈ extra) :
    ∃ w ∈ q.2, ∃ v ∈ q.2, w ≠ v ∧
      w ∉ (Feedback.step (q.1 ++ extra,q.2)).2 ∧ v ∉ (Feedback.step (q.1 ++ extra,q.2)).2 := by
  obtain ⟨a,ha,b,hb,hit⟩ := pairs_spec.mp (List.mem_dedup.mp learned)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp ha)
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hb)
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
  let ps := Contraction.table (names q) q.1
  have two : w ≠ v := by
    intro same
    subst v
    simp [fuse] at hit
  have nd := (collapse_none_iff _).mp ((Feedback.step_fixed_iff q).mp stable w hw)
  have apart := pin_distinct hit ((order_perm (signature ps w)).symm.nodup nd)
  obtain ⟨x₁,x₂,y₁,y₂⟩ := fuse_names hit
  have lost {z : Wedge} (hz : z ∈ q.2)
      (a : e.1.1 ∈ vertices (ordered (signature ps z)))
      (b : e.1.2 ∈ vertices (ordered (signature ps z))) :
      z ∉ (Feedback.step (q.1 ++ extra,q.2)).2 := by
    intro remains
    rw [Feedback.keep_filter] at remains
    have no := Option.isNone_iff_eq_none.mp (List.mem_filter.mp remains).2
    exact roots_join hz added apart ((order_perm _).mem_iff.mp a) ((order_perm _).mem_iff.mp b) no
  exact ⟨w,hw,v,hv,two,lost hw x₁ x₂,lost hv y₁ y₂⟩

theorem learned_collapses_two {q : Query} (stable : Feedback.step q = q) {e : Pin}
    (added : e ∈ learn q) :
    ∃ w ∈ q.2, ∃ v ∈ q.2, w ≠ v ∧
      w ∉ (Feedback.step (add q)).2 ∧ v ∉ (Feedback.step (add q)).2 :=
  selected_collapses_two stable added added

theorem learned_decreases {q : Query} (stable : Feedback.step q = q) (new : learn q ≠ []) :
    (Feedback.step (add q)).2.length < q.2.length := by
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ new
  obtain ⟨w,hw,_,_,_,gone,_⟩ := learned_collapses_two stable he
  have different : Feedback.step (add q) ≠ add q := by
    intro equal
    exact gone (equal.symm ▸ hw)
  exact Feedback.step_decreases different

theorem prepare_decreases {q : Query} (new : learn (Feedback.close q) ≠ []) :
    (prepare q).2.length < (Feedback.close q).2.length := by
  let closed := Feedback.close q
  let pending := add closed
  have progress : (Feedback.step pending).2.length < pending.2.length :=
    learned_decreases (Feedback.close_fixed q) new
  have first : (Feedback.close pending).2.length ≤ (Feedback.step pending).2.length := by
    unfold Feedback.close
    cases h : pending.2.length with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply]
      exact (Feedback.rounds_geometry (Feedback.step pending) n).1.length_le
  exact first.trans_lt progress

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion
