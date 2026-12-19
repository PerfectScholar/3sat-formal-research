import ResidualProbeSharedSeedPairLeafClosureNative

/-! Fold a degree-two vertex, retaining any loop induced by adjacent neighbors. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Folding

open Cslib.Logic.PL Cslib.Complexity
open Pivot (Exact drop drop_iff neighbors neighbors_iff)

abbrev Pattern := Nat × Nat × Nat

def Legal (es : Edges) (v a b : Nat) : Prop :=
  neighbors es v = [a,b] ∧ a ≠ b ∧ v ≠ a ∧ v ≠ b

def mark (es : Edges) (v : Nat) : Option Pattern :=
  match neighbors es v with
  | [a,b] => if a ≠ b ∧ v ≠ a ∧ v ≠ b then some (v,a,b) else none
  | _ => none

def rename (v a b x : Nat) : Nat := if x = a ∨ x = b then v else x

def foldGraph (es : Edges) (p : Pattern) : Edges :=
  (drop es [p.1]).map fun e =>
    (rename p.1 p.2.1 p.2.2 e.1,rename p.1 p.2.1 p.2.2 e.2)

theorem mark_exact {es : Edges} {v : Nat} {p : Pattern} :
    mark es v = some p ↔ p.1 = v ∧ Legal es p.1 p.2.1 p.2.2 := by
  rcases p with ⟨u,a,b⟩
  cases names : neighbors es v with
  | nil =>
    simp [mark,Legal,names]
    aesop
  | cons x xs => cases xs with
    | nil =>
      simp [mark,Legal,names]
      aesop
    | cons y ys => cases ys with
      | nil =>
        by_cases h : x ≠ y ∧ v ≠ x ∧ v ≠ y
        · simp [mark,Legal,names,h]; aesop
        · simp [mark,Legal,names,h]; aesop
      | cons z zs =>
        simp [mark,Legal,names]
        aesop

private theorem local_vertices {es : Edges} {v a b : Nat} (ok : Legal es v a b) :
    v ∈ vertices es ∧ a ∈ vertices es ∧ b ∈ vertices es := by
  have ha : a ∈ neighbors es v := by simp [ok.1]
  have hb : b ∈ neighbors es v := by simp [ok.1]
  have rev : v ∈ neighbors es a := neighbors_iff.mpr (neighbors_iff.mp ha).symm
  exact ⟨(List.mem_filter.mp rev).1,(List.mem_filter.mp ha).1,(List.mem_filter.mp hb).1⟩

private theorem fold_cover_project {es : Edges} {s : Finset Nat} (all : edgeCover es s) (v a b : Nat) :
    edgeCover (foldGraph es (v,a,b)) ((s.erase v).image (rename v a b)) := by
  intro e he
  obtain ⟨f,source,rfl⟩ := List.mem_map.mp he
  obtain ⟨used,left,right⟩ := drop_iff.mp source
  exact (all f used).imp
    (fun hx => Finset.mem_image.mpr ⟨f.1,Finset.mem_erase.mpr ⟨fun eq => left (List.mem_singleton.mpr eq),hx⟩,rfl⟩)
    (fun hx => Finset.mem_image.mpr ⟨f.2,Finset.mem_erase.mpr ⟨fun eq => right (List.mem_singleton.mpr eq),hx⟩,rfl⟩)

private theorem project_saves {es : Edges} {s : Finset Nat} {v a b : Nat}
    (ok : Legal es v a b) (all : edgeCover es s) :
    ((s.erase v).image (rename v a b)).card+1 ≤ s.card := by
  by_cases has : v ∈ s
  · rw [← Finset.card_erase_add_one has]
    exact Nat.add_le_add_right Finset.card_image_le _
  · have forced (x : Nat) (inNeighbors : x ∈ neighbors es v) : x ∈ s := by
      rcases neighbors_iff.mp inNeighbors with forward | backward
      · exact (all _ forward).resolve_left has
      · exact (all _ backward).resolve_right has
    have hasA := forced a (by simp [ok.1])
    have hasB := forced b (by simp [ok.1])
    have subset : (s.erase v).image (rename v a b) ⊆ (s.erase a).image (rename v a b) := by
      intro w used
      obtain ⟨x,was,rfl⟩ := Finset.mem_image.mp used
      by_cases equals : x = a
      · subst x
        exact Finset.mem_image.mpr ⟨b,Finset.mem_erase.mpr ⟨ok.2.1.symm,hasB⟩,by simp [rename]⟩
      · exact Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨equals,(Finset.mem_erase.mp was).2⟩,rfl⟩
    rw [← Finset.card_erase_add_one hasA]
    exact Nat.add_le_add_right ((Finset.card_le_card subset).trans Finset.card_image_le) _

private theorem quotient_names {es : Edges} {v a b x : Nat}
    (ok : Legal es v a b) (used : x ∈ vertices (foldGraph es (v,a,b))) :
    x ≠ a ∧ x ≠ b ∧ (x = v ∨ x ∈ vertices es) := by
  obtain ⟨_,inEdges,eq⟩ := vertices_iff.mp used
  obtain ⟨f,old,rfl⟩ := List.mem_map.mp inEdges
  have originalName (y : Nat) (before : y = f.1 ∨ y = f.2) :
      rename v a b y ≠ a ∧ rename v a b y ≠ b ∧
      (rename v a b y = v ∨ rename v a b y ∈ vertices es) := by
    by_cases changed : y = a ∨ y = b
    · simp [rename,changed,ok.2.2.1,ok.2.2.2]
    · refine ⟨?_,?_,Or.inr ?_⟩
      · simpa [rename,changed] using (fun h => changed (Or.inl h))
      · simpa [rename,changed] using (fun h => changed (Or.inr h))
      · simpa [rename,changed] using vertices_iff.mpr ⟨f,(drop_iff.mp old).1,before⟩
  rcases eq with left | right
  · exact left.symm ▸ originalName f.1 (Or.inl rfl)
  · exact right.symm ▸ originalName f.2 (Or.inr rfl)

def restore (v a b : Nat) (s : Finset Nat) : Finset Nat :=
  if v ∈ s then insert a (insert b (s.erase v)) else insert v s

private theorem restore_size {es : Edges} {v a b : Nat} {s : Finset Nat}
    (ok : Legal es v a b) (inside : s ⊆ (vertices (foldGraph es (v,a,b))).toFinset) :
    (restore v a b s).card = s.card+1 := by
  have noA : a ∉ s := fun h => (quotient_names ok (List.mem_toFinset.mp (inside h))).1 rfl
  have noB : b ∉ s := fun h => (quotient_names ok (List.mem_toFinset.mp (inside h))).2.1 rfl
  by_cases has : v ∈ s
  · have noB' : b ∉ s.erase v := fun h => noB (Finset.mem_of_mem_erase h)
    have noA' : a ∉ insert b (s.erase v) := by
      intro h
      exact (Finset.mem_insert.mp h).elim ok.2.1 (fun h' => noA (Finset.mem_of_mem_erase h'))
    rw [restore,ite_eq_left has,Finset.card_insert_of_notMem noA',Finset.card_insert_of_notMem noB',
      Finset.card_erase_add_one has]
  · simp [restore,has,Finset.card_insert_of_notMem]

private theorem restore_within {es : Edges} {v a b : Nat} {s : Finset Nat}
    (ok : Legal es v a b) (inside : s ⊆ (vertices (foldGraph es (v,a,b))).toFinset) :
    restore v a b s ⊆ (vertices es).toFinset := by
  obtain ⟨here,aHere,bHere⟩ := local_vertices ok
  have valid (x : Nat) (h : x ∈ s) : x ∈ (vertices es).toFinset :=
    List.mem_toFinset.mpr ((quotient_names ok (List.mem_toFinset.mp (inside h))).2.2.elim
      (fun eq => eq.symm ▸ here) id)
  by_cases has : v ∈ s
  · rw [restore,ite_eq_left has]
    intro x selected
    rcases Finset.mem_insert.mp selected with rfl | selected
    · exact List.mem_toFinset.mpr aHere
    · rcases Finset.mem_insert.mp selected with rfl | stays
      · exact List.mem_toFinset.mpr bHere
      · exact valid x (Finset.mem_of_mem_erase stays)
  · rw [restore,ite_eq_right has]
    intro x selected
    rcases Finset.mem_insert.mp selected with rfl | stays
    · exact List.mem_toFinset.mpr here
    · exact valid x stays

theorem restore_covers {es : Edges} {v a b : Nat} {s : Finset Nat}
    (ok : Legal es v a b) (all : edgeCover (foldGraph es (v,a,b)) s) :
    edgeCover es (restore v a b s) := by
  have carry (x : Nat) (outside : x ≠ v) (h : rename v a b x ∈ s) : x ∈ restore v a b s := by
    by_cases changed : x = a ∨ x = b
    · have has : v ∈ s := by simpa [rename,changed] using h
      rcases changed with rfl | rfl <;> simp [restore,has]
    · have same : x ∈ s := by simpa [rename,changed] using h
      by_cases has : v ∈ s
      · exact by simp [restore,has,outside,same]
      · exact by simp [restore,has,same]
  have localEdge (x : Nat) (seen : x ∈ neighbors es v) :
      v ∈ restore v a b s ∨ x ∈ restore v a b s := by
    by_cases has : v ∈ s
    · rw [ok.1] at seen
      rcases (show x = a ∨ x = b from by simpa using seen) with rfl | rfl <;> simp [restore,has]
    · exact Or.inl (by simp [restore,has])
  intro e seen
  rcases e with ⟨u,w⟩
  by_cases left : u = v
  · subst u
    exact localEdge w (neighbors_iff.mpr (Or.inl seen))
  by_cases right : w = v
  · subst w
    exact (localEdge u (neighbors_iff.mpr (Or.inr seen))).symm
  have folded : (rename v a b u,rename v a b w) ∈ foldGraph es (v,a,b) :=
    List.mem_map.mpr ⟨(u,w),drop_iff.mpr ⟨seen,by simpa using left,by simpa using right⟩,rfl⟩
  exact (all _ folded).imp (carry u left) (carry w right)

theorem fold_exact {es : Edges} {v a b n : Nat} (ok : Legal es v a b)
    (folded : Exact (foldGraph es (v,a,b)) n) : Exact es (n+1) := by
  obtain ⟨⟨s,inside,valid,cost⟩,lower⟩ := folded
  refine ⟨⟨restore v a b s,restore_within ok inside,restore_covers ok valid,?_⟩,?_⟩
  · rw [restore_size ok inside,cost]
  · intro t cover
    exact (Nat.add_le_add_right (lower _ (fold_cover_project cover v a b)) 1).trans (project_saves ok cover)

theorem folded_vertex_subset {es : Edges} {v a b : Nat} (ok : Legal es v a b) :
    (vertices (foldGraph es (v,a,b))).toFinset ⊆ ((vertices es).toFinset.erase a).erase b := by
  intro x used
  obtain ⟨left,right,renamed⟩ := quotient_names ok (List.mem_toFinset.mp used)
  exact Finset.mem_erase.mpr ⟨right,Finset.mem_erase.mpr ⟨left,List.mem_toFinset.mpr
    (renamed.elim (fun eq => eq.symm ▸ (local_vertices ok).1) id)⟩⟩

theorem folded_vertex_charge {es : Edges} {v a b : Nat} (ok : Legal es v a b) :
    (vertices (foldGraph es (v,a,b))).length+2 ≤ (vertices es).length := by
  let before := (vertices es).toFinset
  obtain ⟨_,left,right⟩ := local_vertices ok
  have eraseA := Finset.card_erase_add_one (List.mem_toFinset.mpr left)
  have bStill : b ∈ before.erase a := Finset.mem_erase.mpr ⟨ok.2.1.symm,List.mem_toFinset.mpr right⟩
  have eraseB := Finset.card_erase_add_one bStill
  have bounded := Finset.card_le_card (folded_vertex_subset ok)
  have same (g : Edges) : (vertices g).toFinset.card = (vertices g).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  change (vertices (foldGraph es (v,a,b))).toFinset.card ≤ ((before.erase a).erase b).card at bounded
  change (before.erase a).card+1 = before.card at eraseA
  have bcard : before.card = (vertices es).length := same es
  rw [same] at bounded
  rw [bcard] at eraseA
  omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves.Closure.Folding
