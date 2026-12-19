import ResidualCNFParityEliminationSupportForestNative
import Mathlib.Data.Fintype.BigOperators

/-! A spanning forest is a complete coordinate system for realizable edge profiles. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

structure Spanning (full tree : List Edge) : Prop where
  subset : tree.Sublist full
  forest : Forest tree
  path : ∀ e ∈ full, Linked tree e.1 e.2

private theorem linked_mono {before after : List Edge} (inside : before ⊆ after) {u v : Nat}
    (path : Linked before u v) : Linked after u v :=
  Relation.EqvGen.mono (fun _ _ used => inside used) _ _ path

private theorem single_edge {edges : List Edge} {e : Edge} (used : e ∈ edges) : Linked edges e.1 e.2 :=
  Relation.EqvGen.rel _ _ (by simpa using used)

theorem forest_nodup {edges : List Edge} (forest : Forest edges) : edges.Nodup := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    obtain ⟨separate,tailForest⟩ := forest
    exact List.nodup_cons.mpr ⟨fun used => separate (single_edge used),ih tailForest⟩

def keepEdge (tree : List Edge) (e : Edge) : List Edge :=
  if forestCheck (e :: tree) then e :: tree else tree

def greedyTree (edges : List Edge) : List Edge := edges.foldr (fun e tree => keepEdge tree e) []

theorem greedyTree_spans {edges : List Edge} (distinct : edges.Nodup) : Spanning edges (greedyTree edges) := by
  induction edges with
  | nil => exact ⟨List.Sublist.refl _,trivial,by simp⟩
  | cons e es ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    have known := ih nd
    let tree := greedyTree es
    have ndNew : (e :: tree).Nodup := List.nodup_cons.mpr
      ⟨fun used => fresh (known.subset.subset used),forest_nodup known.forest⟩
    change Spanning (e :: es) (if forestCheck (e :: tree) then e :: tree else tree)
    by_cases add : forestCheck (e :: tree) = true
    · rw [ite_eq_left add]
      refine ⟨known.subset.cons_cons e,(forestCheck_exact ndNew).mp add,?_⟩
      intro d used
      rcases List.mem_cons.mp used with same | older
      · subst d
        exact single_edge List.mem_cons_self
      · exact linked_mono (fun _ => List.mem_cons_of_mem _) (known.path d older)
    · rw [ite_eq_right add]
      refine ⟨known.subset.cons e,known.forest,?_⟩
      intro d used
      rcases List.mem_cons.mp used with same | older
      · subst d
        by_contra disconnected
        exact add ((forestCheck_exact ndNew).mpr ⟨disconnected,known.forest⟩)
      · exact known.path d older

private theorem voltage_trans (p : Potential) (u v w : Nat) :
    edgeBit p (u,w) = (edgeBit p (u,v) ^^ edgeBit p (v,w)) := by
  unfold edgeBit
  cases p u <;> cases p v <;> cases p w <;> rfl

theorem linked_labels_agree {edges : List Edge} {p q : Potential}
    (agree : ∀ e ∈ edges, edgeBit p e = edgeBit q e) {u v : Nat} (path : Linked edges u v) :
    edgeBit p (u,v) = edgeBit q (u,v) := by
  induction path with
  | rel _ _ used => exact agree _ used
  | refl => simp [edgeBit]
  | symm x y _ ih => simpa [edgeBit,Bool.xor_comm] using ih
  | trans x y z _ _ first last =>
    rw [voltage_trans p x y z,voltage_trans q x y z,first,last]

abbrev EdgeAssignments (edges : List Edge) := (↥edges.toFinset → Bool)

def RealizableProfiles (edges : List Edge) := {bits : EdgeAssignments edges //
  ∃ p : Potential, ∀ e : ↥edges.toFinset, edgeBit p e.1 = bits e}

private def restrictProfile {full tree : List Edge} (basis : Spanning full tree) (bits : RealizableProfiles full) :
    EdgeAssignments tree := fun e => bits.1 ⟨e.1,List.mem_toFinset.mpr (basis.subset.subset (List.mem_toFinset.mp e.2))⟩

noncomputable def profileEquiv {full tree : List Edge} (basis : Spanning full tree) :
    RealizableProfiles full ≃ EdgeAssignments tree := by
  classical
  refine Equiv.ofBijective (restrictProfile basis) ⟨?_,?_⟩
  · intro left right same
    obtain ⟨p,hp⟩ := left.2
    obtain ⟨q,hq⟩ := right.2
    have agree (e : Edge) (used : e ∈ tree) : edgeBit p e = edgeBit q e := by
      let eTree : ↥tree.toFinset := ⟨e,List.mem_toFinset.mpr used⟩
      let eFull : ↥full.toFinset := ⟨e,List.mem_toFinset.mpr (basis.subset.subset used)⟩
      exact (hp eFull).trans ((congrFun same eTree).trans (hq eFull).symm)
    apply Subtype.ext
    funext e
    have matchEdge := linked_labels_agree agree (basis.path e.1 (List.mem_toFinset.mp e.2))
    have sameVal : edgeBit p e.1 = edgeBit q e.1 := by simpa using matchEdge
    exact (hp e).symm.trans (sameVal.trans (hq e))
  · intro labels
    let φ : Labels := fun e => if seen : e ∈ tree.toFinset then labels ⟨e,seen⟩ else false
    obtain ⟨p,realizes⟩ := forest_realizes basis.forest φ
    refine ⟨⟨fun e => edgeBit p e.1, p, fun _ => rfl⟩,?_⟩
    funext e
    have value : φ e.1 = labels e := dite_eq_left e.2
    exact (realizes e.1 (List.mem_toFinset.mp e.2)).trans value

theorem profile_count {full tree : List Edge} (basis : Spanning full tree) :
    Nat.card (RealizableProfiles full) = 2 ^ tree.length := by
  rw [Nat.card_congr (profileEquiv basis),Nat.card_eq_fintype_card]
  simp only [EdgeAssignments,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  rw [List.toFinset_card_of_nodup (forest_nodup basis.forest)]

theorem profile_count_greedy {edges : List Edge} (distinct : edges.Nodup) :
    Nat.card (RealizableProfiles edges) = 2 ^ (greedyTree edges).length :=
  profile_count (greedyTree_spans distinct)

private abbrev encEdge := encPair encNat encNat
private abbrev encEdges := encList encEdge

private theorem keepEdge_poly :
    ComputableInPolyTime (fun p : List Edge × Edge => keepEdge p.1 p.2) (encPair encEdges encEdge) encEdges := by
  let tree := fst encEdges encEdge
  let e := snd encEdges encEdge
  have add := cons' e tree
  exact (forestCheck_poly.comp add).ite add tree

attribute [local irreducible] keepEdge

set_option maxHeartbeats 950000 in
theorem greedyTree_poly : ComputableInPolyTime greedyTree encEdges encEdges := by
  let state := encPair encEdges encEdges
  let tree := (fst state encEdge).snd'
  let e := snd state encEdge
  have stateEdge := tree.prod e
  have step := keepEdge_poly.comp stateEdge
  have reverse : ComputableInPolyTime List.reverse encEdges encEdges := by fun_prop
  have folded : greedyTree = fun xs : List Edge => xs.reverse.foldl keepEdge [] := by
    funext xs
    simp only [greedyTree,List.foldr_eq_foldl_reverse]
  rw [folded]
  refine foldlWithInput_of_bounded_growth (encA := encEdge) (encL := encEdges) (encB := encEdges)
    (list := List.reverse) (step := fun (_ : List Edge) => keepEdge)
    (growth := fun xs => 2 * (encEdges xs).length + 1) (const ([] : List Edge))
    ⟨reverse,step,inferInstance,inferInstance⟩
    ⟨((PolyBounded.const 2).mul PolyBounded.self).add (.const 1),?_⟩
  intro xs kept d used
  have bits := length_le_encList_of_mem encEdge (List.mem_reverse.mp used)
  unfold keepEdge
  split
  · simp only [encEdges,encList_cons,List.length_append,length_frame]
    omega
  · omega

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest

#print axioms CanonicalResidual.ParityElimination.WidthTwo.SupportForest.greedyTree_spans
#print axioms CanonicalResidual.ParityElimination.WidthTwo.SupportForest.linked_labels_agree
#print axioms CanonicalResidual.ParityElimination.WidthTwo.SupportForest.profile_count_greedy
#print axioms CanonicalResidual.ParityElimination.WidthTwo.SupportForest.greedyTree_poly
