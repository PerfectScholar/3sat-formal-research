import ResidualChoiceSingleBlockerInput

/-! The exact #400 projection has one obstruction per eliminated row on this image. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.SingleBlocker

open Cslib.Logic.PL Cslib.Complexity
open ConflictTransversal (Vertex actual block block_iff blocks)

theorem arc_at {f : CNF Nat} {s : Vertex} {l : Lit} (found : actual f s = some l) (x : Nat) :
    (x,rightName s) ∈ arcs f ↔ x = blocker l := by
  constructor
  · intro seen
    obtain ⟨s',l',actualLit,eq,point⟩ := arc_iff.mp seen
    have same := rightName_injective point
    subst s'
    have sameLit := Option.some.inj (actualLit.symm.trans found)
    simpa only [sameLit] using eq
  · rintro rfl
    exact arc_iff.mpr ⟨s,l,found,rfl,rfl⟩

theorem no_units (f : CNF Nat) (size : ∀ r ∈ f, 2 ≤ r.length)
    (distinct : ∀ r ∈ f, r.Nodup) : units (compile f) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x blocked
  obtain ⟨r,used,covers⟩ := List.any_eq_true.mp (List.mem_filter.mp blocked).2
  change r ∈ menus f at used
  obtain ⟨base,seen,rfl⟩ := List.mem_map.mp used
  obtain ⟨⟨c,i⟩,row,rfl⟩ := List.mem_map.mp seen
  have loc := List.mem_zipIdx_iff_getElem?.mp row
  have member := List.mem_of_getElem? loc
  have bound := size c member
  have diff := distinct c member
  rcases c with _ | ⟨l,_ | ⟨k,tail⟩⟩ <;> simp at bound
  have getL : actual f (i,0) = some l := by simp [actual,loc]
  have getK : actual f (i,1) = some k := by simp [actual,loc]
  have first : rightName (i,0) ∈ (block (l :: k :: tail,i)).map rightName :=
    List.mem_map_of_mem (block_iff.mpr ⟨rfl,by simp⟩)
  have second : rightName (i,1) ∈ (block (l :: k :: tail,i)).map rightName :=
    List.mem_map_of_mem (block_iff.mpr ⟨rfl,by simp⟩)
  have eqL := (arc_at getL x).mp (List.contains_iff_mem.mp (List.all_eq_true.mp covers _ first))
  have eqK := (arc_at getK x).mp (List.contains_iff_mem.mp (List.all_eq_true.mp covers _ second))
  have equal := blocker_injective (eqL.symm.trans eqK)
  subst k
  simp at diff

private theorem singleton_blocker {f : CNF Nat} {s : Vertex} {l : Lit}
    (found : actual f s = some l) :
    blockers (pairs f).flatten (arcs f) (rightName s) = [blocker l] := by
  let xs := blockers (pairs f).flatten (arcs f) (rightName s)
  have nodup : xs.Nodup := (List.filter_sublist).nodup (pairs_disjoint f)
  have every (x : Nat) : x ∈ xs ↔ x = blocker l := by
    change x ∈ List.filter _ (pairs f).flatten ↔ _
    rw [List.mem_filter,List.contains_iff_mem,arc_at found]
    refine ⟨And.right,?_⟩
    rintro rfl
    have used : l ∈ f.flatten := by
      rw [← ConflictTransversal.sites_values]
      exact List.mem_map_of_mem (ConflictTransversal.site_iff.mpr found)
    have nameMem : l.1 ∈ f.vars := List.mem_map_of_mem used
    exact ⟨in_pairs.mpr ⟨(l.1,!l.2),nameMem,rfl⟩,rfl⟩
  have live := (every (blocker l)).mpr rfl
  cases got : xs with
  | nil => simp [got] at live
  | cons x tail =>
    have equal := (every x).mp (got ▸ List.mem_cons_self)
    cases tail with
    | nil => simp [xs] at got ⊢; rw [got,equal]
    | cons y tail =>
      have e := (every y).mp (got ▸ List.mem_cons_of_mem x List.mem_cons_self)
      have dup : x = y := equal.trans e.symm
      subst y
      simp [got,equal] at nodup

private theorem tuples_one (f : CNF Nat) (i : Nat) (xs : List (Lit × Nat)) (k : Nat)
    (fits : xs.length ≤ k) (indexed : ∀ s ∈ xs, actual f (i,s.2) = some s.1) :
    tuples (pairs f).flatten (arcs f) k (xs.map fun s => rightName (i,s.2)) =
      [xs.map (blocker ∘ Prod.fst)] := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x tail ih =>
    cases k with
    | zero => simp at fits
    | succ k =>
      have less : tail.length ≤ k := by simpa using fits
      have rest : ∀ s ∈ tail, actual f (i,s.2) = some s.1 :=
        fun s hs => indexed s (List.mem_cons_of_mem _ hs)
      simp only [List.map_cons,tuples,singleton_blocker (indexed x List.mem_cons_self),ih k less rest,
        prepend,List.flatMap_cons,List.flatMap_nil,List.map_nil,List.append_nil,Function.comp_apply]

theorem forbidden_eq (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3)
    (distinct : ∀ r ∈ f, r.Nodup) :
    forbidden (pairs f).flatten (arcs f) (menus f) = f.map (List.map blocker) := by
  unfold forbidden menus blocks
  simp only [List.map_map,List.flatMap_map,Function.comp_apply]
  have zipped :
      f.map (List.map blocker) = f.zipIdx.flatMap (fun p => [p.1.map blocker]) := by
    have flat (ps : List (Clause Nat × Nat)) :
        ps.flatMap (fun p => [p.1.map blocker]) = ps.map (fun p => p.1.map blocker) := by
      induction ps with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    rw [flat]
    exact (congrArg (List.map (List.map blocker)) (List.zipIdx_map_fst 0 f)).symm.trans
      (List.map_map (g := List.map blocker) (f := Prod.fst) (l := f.zipIdx))
  rw [zipped]
  apply List.flatMap_congr
  rintro ⟨r,i⟩ hr
  have loc := List.mem_zipIdx_iff_getElem?.mp hr
  have present := List.mem_of_getElem? loc
  have indexed (s : Lit × Nat) (hs : s ∈ r.zipIdx) : actual f (i,s.2) = some s.1 := by
    have atSlot := List.mem_zipIdx_iff_getElem?.mp hs
    simp [actual,loc,atSlot]
  have labels : (block (r,i)).map rightName = r.zipIdx.map (fun s => rightName (i,s.2)) := by
    unfold block
    rw [List.map_map,List.range_eq_range',← List.zipIdx_map_snd 0 r,List.map_map]
    rfl
  have shape : (r.map blocker).Nodup := (distinct r present).map (fun _ _ h => blocker_injective h)
  have zipNames : r.zipIdx.map (blocker ∘ Prod.fst) = r.map blocker := by
    rw [← List.map_map,List.zipIdx_map_fst]
  rw [labels,tuples_one f i r.zipIdx 3 (by simpa using width r present) indexed,zipNames]
  simp [List.dedup_eq_self.mpr shape]

def collapsed (f : CNF Nat) : CNF Nat := positive (pairs f) ++ negative (f.map (List.map blocker))

theorem project_collapses (f : CNF Nat) :
    project (fromThreeSAT f) = collapsed (prepared f) := by
  have size (r : Clause Nat) (hr : r ∈ prepared f) := (prepared_row f hr).1
  have distinct (r : Clause Nat) (hr : r ∈ prepared f) := (prepared_row f hr).2
  have none := no_units (prepared f) (fun r hr => (size r hr).1) distinct
  have emptyKeep : keep [] (pairs (prepared f)) = pairs (prepared f) := by simp [keep]
  have forced := none
  change units (fromThreeSAT f) = [] at forced
  unfold project collapsed
  rw [forced]
  simp only [fromThreeSAT,compile,emptyKeep,List.map_nil,negative,List.append_nil]
  rw [forbidden_eq _ (fun r hr => (size r hr).2) distinct]

structure Fits (p : Choices) : Prop extends Oriented p where
  separate : (p.2.1.flatten ++ p.2.2.flatten).Nodup
  paired : ∀ r ∈ p.2.1, r.length = 2
  menuSize : ∀ r ∈ p.2.2, 2 ≤ r.length
  rightOnce : ∀ y ∈ p.2.2.flatten, (p.1.map Prod.snd).count y = 1
  leftTwice : ∀ x, (p.1.map Prod.fst).count x ≤ 2
  unpinned : units p = []

theorem small_components {p : Choices} (sh : Fits p) :
    ConflictTransversal.SmallComponents (p.2.1 ++ p.2.2,p.1) := by
  have targetUnique : (p.1.map Prod.snd).Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro v
    by_cases seen : v ∈ p.1.map Prod.snd
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp seen
      exact Nat.le_of_eq (sh.rightOnce _ (sh.cross e he).2)
    · rw [List.count_eq_zero.mpr seen]
      decide
  have sourceUnique {x y z : Nat} (a : (x,z) ∈ p.1) (b : (y,z) ∈ p.1) : x = y := by
    have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.snd targetUnique)).mp targetUnique
    exact congrArg Prod.fst (inj (x,z) a (y,z) b rfl)
  let leaves := fun (u : Nat) => (p.1.filter fun e => e.1 == u).map Prod.snd
  have leaf {u v : Nat} : v ∈ leaves u ↔ (u,v) ∈ p.1 := by
    simp only [leaves,List.mem_map,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨⟨x,y⟩,⟨used,sameLeft⟩,sameRight⟩
      change x = u at sameLeft
      change y = v at sameRight
      subst x
      subst y
      exact used
    · intro used
      exact ⟨(u,v),⟨used,rfl⟩,rfl⟩
  have size (u : Nat) : (leaves u).length ≤ 2 := by
    simpa only [leaves,List.length_map,← List.countP_eq_length_filter,List.count_eq_countP,
      List.countP_map,Function.comp_def] using sh.leftTwice u
  have star (u : Nat) (root : u ∉ p.2.2.flatten) {v : Nat} (used : v ∈ u :: leaves u) :
      ∃ group : Row, v ∈ group ∧ group.length ≤ 3 ∧
        ∀ x ∈ group, ∀ y, ConflictTransversal.Adjacent p.1 x y → y ∈ group := by
    refine ⟨u :: leaves u,used,by simp only [List.length_cons]; have := size u; omega,?_⟩
    intro x hx y edge
    rcases List.mem_cons.mp hx with rfl | atLeaf
    · rcases edge with forward | back
      · exact List.mem_cons_of_mem _ (leaf.mpr forward)
      · exact (root (sh.cross _ back).2).elim
    · have toLeaf := leaf.mp atLeaf
      rcases edge with forward | back
      · exact (sh.disjoint x (sh.cross _ forward).1 (sh.cross _ toLeaf).2).elim
      · have same := sourceUnique toLeaf back
        exact List.mem_cons.mpr (Or.inl same.symm)
  intro v
  by_cases right : v ∈ p.2.2.flatten
  · have existsEdge : v ∈ p.1.map Prod.snd :=
      List.count_pos_iff.mp (by rw [sh.rightOnce v right]; decide)
    obtain ⟨⟨x,y⟩,used,rfl⟩ := List.mem_map.mp existsEdge
    exact star x (sh.disjoint _ (sh.cross _ used).1) (List.mem_cons_of_mem _ (leaf.mpr used))
  · exact star v right List.mem_cons_self

theorem fromThreeSAT_fits (f : CNF Nat) : Fits (fromThreeSAT f) := by
  have width (r : Clause Nat) (hr : r ∈ prepared f) := (prepared_row f hr).1
  have oriented : Oriented (fromThreeSAT f) :=
    compile_oriented (prepared f) (fun r hr => (width r hr).2)
  refine ⟨oriented,?_,?_,?_,fun y hy => unique_right_arc (prepared f) hy,?_,
    no_units _ (fun r hr => (width r hr).1) (fun r hr => (prepared_row f hr).2)⟩
  · exact List.nodup_append.mpr ⟨pairs_disjoint _,menus_disjoint _,
      fun x hx y hy same => oriented.disjoint x hx (by simpa only [same] using hy)⟩
  · intro r hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    rfl
  · intro r hr
    obtain ⟨base,used,rfl⟩ := List.mem_map.mp hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    simpa [block] using (width p.1 (List.fst_mem_of_mem_zipIdx hp)).1
  · intro x
    change ((arcs (prepared f)).map Prod.fst).count x ≤ 2
    by_cases present : x ∈ (arcs (prepared f)).map Prod.fst
    · obtain ⟨⟨u,v⟩,uv,rfl⟩ := List.mem_map.mp present
      obtain ⟨_,l,_,rfl,_⟩ := arc_iff.mp uv
      rw [arc_counts]
      exact prepared_signed_cap f l
    · simp [List.count_eq_zero.mpr present]

theorem output_exact (f : CNF Nat) :
    (project (fromThreeSAT f)).Satisfiable ↔ f ∈ ThreeSAT :=
  (project_sat (fromThreeSAT_fits f).toOriented).trans (fromThreeSAT_exact f)

theorem output_rows (f : CNF Nat) :
    (project (fromThreeSAT f)).length = (normalize f).length + 2*(normalize f).vars.length := by
  obtain ⟨names,rows⟩ := prepared_counts f
  rw [project_collapses]
  simp [collapsed,positive,negative,pairs,names,rows]
  omega

end CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.SingleBlocker
