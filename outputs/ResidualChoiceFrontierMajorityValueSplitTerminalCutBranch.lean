import ResidualChoiceFrontierMajorityValueSplitTerminalCutPivotPeel

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Branch

open Merge (Edges Arc Walk connected connected_exact walk_eq)
open SignedSharing (Form Triple Source rowHolds)

def withoutVertex (g : Edges) (p : Nat) : Edges :=
  g.filter fun e => e.1 != p && e.2 != p

theorem mem_withoutVertex {g : Edges} {p : Nat} {e : Nat × Nat} :
    e ∈ withoutVertex g p ↔ e ∈ g ∧ e.1 ≠ p ∧ e.2 ≠ p := by
  simp only [withoutVertex,List.mem_filter,Bool.and_eq_true,bne_iff_ne]

theorem withoutVertex_mono {g h : Edges} (sub : g ⊆ h) (p : Nat) :
    withoutVertex g p ⊆ withoutVertex h p := by
  intro e h
  obtain ⟨used,ne1,ne2⟩ := mem_withoutVertex.mp h
  exact mem_withoutVertex.mpr ⟨sub used,ne1,ne2⟩

theorem withoutVertex_pivot_isolated (g : Edges) (p x : Nat) :
    Walk (withoutVertex g p) p x ↔ x = p := by
  constructor
  · intro route
    have invariant (u v : Nat) (arc : Arc (withoutVertex g p) u v) :
        (u == p) = (v == p) := by
      have off (e : Nat × Nat) (used : e ∈ withoutVertex g p) : (e.1 == p) = (e.2 == p) := by
        obtain ⟨_,ne1,ne2⟩ := mem_withoutVertex.mp used
        simp [ne1,ne2]
      exact arc.elim (off (u,v)) (fun h => (off (v,u) h).symm)
    have invariantPath := walk_eq (fun x => x == p) invariant route
    apply beq_iff_eq.mp
    exact invariantPath.symm.trans (beq_self_eq_true p)
  · rintro rfl
    exact .refl

def keep (g : Edges) (pins : Nat × Nat) (p x : Nat) : Bool :=
  x == p || connected (withoutVertex g p) pins.1 x || connected (withoutVertex g p) pins.2 x

theorem keep_exact (g : Edges) (pins : Nat × Nat) (p x : Nat) :
    keep g pins p x = true ↔ x = p ∨ Walk (withoutVertex g p) pins.1 x ∨
      Walk (withoutVertex g p) pins.2 x := by
  simp only [keep,Bool.or_eq_true,beq_iff_eq,connected_exact,or_assoc]

theorem keep_pivot (g : Edges) (pins : Nat × Nat) (p : Nat) : keep g pins p p = true :=
  (keep_exact ..).mpr (.inl rfl)

theorem keep_first (g : Edges) (pins : Nat × Nat) (p : Nat) : keep g pins p pins.1 = true :=
  (keep_exact ..).mpr (.inr (.inl .refl))

theorem keep_second (g : Edges) (pins : Nat × Nat) (p : Nat) : keep g pins p pins.2 = true :=
  (keep_exact ..).mpr (.inr (.inr .refl))

private theorem keep_arc {g : Edges} {pins : Nat × Nat} {p x y : Nat}
    (arc : Arc (withoutVertex g p) x y) (off : x ≠ p) (live : keep g pins p x = true) :
    keep g pins p y = true := by
  rcases (keep_exact ..).mp live with same | left | right
  · exact (off same).elim
  · exact (keep_exact ..).mpr (.inr (.inl (left.tail arc)))
  · exact (keep_exact ..).mpr (.inr (.inr (right.tail arc)))

theorem forkEdges {f : Form} {r : Triple} (used : r ∈ f) :
    (r.1 ≠ r.2.1 → Arc (support f) r.1 r.2.1) ∧
    (r.1 ≠ r.2.2 → Arc (support f) r.1 r.2.2) := by
  have add (x y : Nat) (slot : edge x y ∈ rowEdges r) (diff : x ≠ y) : Arc (support f) x y := by
    have on (u v : Nat) (same : edge x y = (u,v)) (off : u ≠ v) : (u,v) ∈ support f := by
      refine List.mem_dedup.mpr (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r,used,?_⟩,bne_iff_ne.mpr off⟩)
      exact same ▸ slot
    rcases Nat.le_total x y with xy | yx
    · exact .inl (on _ _ (by simp [edge,min_eq_left xy,max_eq_right xy]) diff)
    · exact .inr (on _ _ (by simp [edge,min_eq_right yx,max_eq_left yx]) diff.symm)
  exact ⟨add _ _ (by simp [rowEdges]),add _ _ (by simp [rowEdges])⟩

theorem keep_agrees {g : Edges} {pins : Nat × Nat} {p x y : Nat}
    (link : x ≠ y → Arc g x y) (xOff : x ≠ p) (yOff : y ≠ p) :
    keep g pins p x = keep g pins p y := by
  by_cases same : x = y
  · rw [same]
  have arc : Arc (withoutVertex g p) x y := (link same).imp
    (fun h => mem_withoutVertex.mpr ⟨h,xOff,yOff⟩)
    (fun h => mem_withoutVertex.mpr ⟨h,yOff,xOff⟩)
  exact Bool.eq_iff_iff.mpr ⟨keep_arc arc xOff,keep_arc arc.symm yOff⟩

def keepRow (g : Edges) (pins : Nat × Nat) (p : Nat) (r : Triple) : Bool :=
  keep g pins p r.1 && keep g pins p r.2.1 && keep g pins p r.2.2

theorem keepRow_exact (g : Edges) (pins : Nat × Nat) (p : Nat) (r : Triple) :
    keepRow g pins p r = true ↔ keep g pins p r.1 = true ∧ keep g pins p r.2.1 = true ∧
      keep g pins p r.2.2 = true := by
  simp only [keepRow,Bool.and_eq_true,and_assoc]

def detachRows (f : Form) (pins : Nat × Nat) (p : Nat) : Form :=
  f.filter (keepRow (support f) pins p)

def detach (q : Query) (p : Nat) : Query := (detachRows q.1 q.2 p,q.2)

def lift (q : Query) (p : Nat) (b : Nat → Bool) (x : Nat) : Bool :=
  if keep (support q.1) q.2 p x then b x else b p

set_option maxHeartbeats 1250000 in
theorem detach_lifts (q : Query) (p : Nat) (b : Nat → Bool)
    (reduced : Source (detach q p).1 b) : Source q.1 (lift q p b) := by
  intro r used
  let active := keep (support q.1) q.2 p
  have atPivot : active p = true := keep_pivot ..
  let a := lift q p b
  have atKeep (v : Nat) (live : active v = true) : a v = b v := by
    change (if active v then b v else b p) = b v
    simp only [live,ite_true]
  have atDrop (v : Nat) (off : active v = false) : a v = b p := by
    change (if active v then b v else b p) = b p
    simp only [off,Bool.false_eq_true,ite_false]
  have atRoot : a p = b p := atKeep _ atPivot
  have rowExact := keepRow_exact (support q.1) q.2 p r
  by_cases valid : keepRow (support q.1) q.2 p r = true
  · obtain ⟨x,y,z⟩ := rowExact.mp valid
    have checked := reduced r (List.mem_filter.mpr ⟨used,valid⟩)
    exact checked.imp (fun h => (atKeep _ x).trans (h.trans (atKeep _ y).symm))
      (fun h => (atKeep _ x).trans (h.trans (atKeep _ z).symm))
  · have links := forkEdges used
    by_cases center : r.1 = p
    · have centerLive : active r.1 = true := by rw [center]; exact atPivot
      cases y : active r.2.1
      · exact .inl ((congrArg a center).trans (atRoot.trans (atDrop _ y).symm))
      · have z : active r.2.2 = false := by
          apply Bool.eq_false_iff.mpr
          intro hz
          exact valid (rowExact.mpr ⟨centerLive,y,hz⟩)
        exact .inr ((congrArg a center).trans (atRoot.trans (atDrop _ z).symm))
    · have sameOrRoot (v : Nat) (link : r.1 ≠ v → Arc (support q.1) r.1 v) :
          v = p ∨ active r.1 = active v := by
        by_cases same : v = p
        · exact .inl same
        · exact .inr (keep_agrees link center same)
      have y := sameOrRoot r.2.1 links.1
      have z := sameOrRoot r.2.2 links.2
      have off : active r.1 = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        have live (v : Nat) (shape : v = p ∨ active r.1 = active v) : active v = true :=
          shape.elim (fun h => by rw [h]; exact atPivot) (fun h => h.symm.trans on)
        exact valid (rowExact.mpr ⟨on,live _ y,live _ z⟩)
      have endpoint : a r.2.1 = b p :=
        y.elim (fun e => (congrArg a e).trans atRoot) (fun e => atDrop _ (e.symm.trans off))
      exact .inl ((atDrop _ off).trans endpoint.symm)

theorem detach_sublist (q : Query) (p : Nat) : (detach q p).1.Sublist q.1 := List.filter_sublist

theorem detach_pinned (q : Query) (p : Nat) : Pinned (detach q p) ↔ Pinned q := by
  constructor
  · rintro ⟨b,model,lo,hi⟩
    refine ⟨lift q p b,detach_lifts q p b model,?_,?_⟩
    · simpa only [lift,keep_first,ite_true] using (show b q.2.1 = true from lo)
    · simpa only [lift,keep_second,ite_true] using (show b q.2.2 = false from hi)
  · rintro ⟨b,model,lo,hi⟩
    exact ⟨b,fun r hr => model r ((detach_sublist q p).subset hr),lo,hi⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Branch
