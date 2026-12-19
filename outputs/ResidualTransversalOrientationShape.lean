import ResidualTransversalOrientation

/-! Two expansions suffice to identify all vertices of a complete bipartite component. -/
namespace CanonicalResidual.ConflictTransversal.Orientation

open CanonicalResidual.ConflictTransversal

private theorem one_cell {cs : List (Squares.Cell Nat)} (unique : (cs.flatMap Squares.nodes).Nodup)
    {c d : Squares.Cell Nat} (hc : c ∈ cs) (hd : d ∈ cs) {v : Nat} (vc : v ∈ Squares.nodes c) (vd : v ∈ Squares.nodes d) : c = d := by
  induction cs with
  | nil => simp at hc
  | cons first cs ih =>
    obtain ⟨_,tail,disjoint⟩ := List.nodup_append.mp unique
    rcases List.mem_cons.mp hc with eq | hcTail
    · subst c
      rcases List.mem_cons.mp hd with eq | hdTail
      · exact eq.symm
      · exact (disjoint _ vc _ (List.mem_flatMap.mpr ⟨d,hdTail,vd⟩) rfl).elim
    · rcases List.mem_cons.mp hd with eq | hdTail
      · subst d
        exact (disjoint _ vd _ (List.mem_flatMap.mpr ⟨c,hcTail,vc⟩) rfl).elim
      · exact ih tail hcTail hdTail

private theorem cell_adjacency {cs : List (Squares.Cell Nat)} (unique : (cs.flatMap Squares.nodes).Nodup)
    {c : Squares.Cell Nat} (hc : c ∈ cs) {u v : Nat} (hu : u ∈ Squares.nodes c) :
    Adjacent (Squares.edges cs) u v ↔ (u ∈ c.1 ∧ v ∈ c.2) ∨ (u ∈ c.2 ∧ v ∈ c.1) := by
  constructor
  · rintro (forward | backward)
    · obtain ⟨d,hd,ud,vd⟩ := Squares.edge_mem.mp forward
      have same := one_cell unique hc hd hu (List.mem_append_left _ ud)
      exact Or.inl ⟨same ▸ ud,same ▸ vd⟩
    · obtain ⟨d,hd,vd,ud⟩ := Squares.edge_mem.mp backward
      have same := one_cell unique hc hd hu (List.mem_append_right _ ud)
      exact Or.inr ⟨same ▸ ud,same ▸ vd⟩
  · rintro (⟨left,right⟩ | ⟨right,left⟩)
    · exact Or.inl (Squares.edge_mem.mpr ⟨c,hc,left,right⟩)
    · exact Or.inr (Squares.edge_mem.mpr ⟨c,hc,left,right⟩)

private theorem close_cell {cs : List (Squares.Cell Nat)} (unique : (cs.flatMap Squares.nodes).Nodup)
    {c : Squares.Cell Nat} (hc : c ∈ cs) (l : c.1 ≠ []) (r : c.2 ≠ []) {u v : Nat} (hu : u ∈ Squares.nodes c) :
    v ∈ close (Squares.edges cs) u ↔ v ∈ Squares.nodes c := by
  have stays {xs : List Nat} (inCell : xs ⊆ Squares.nodes c) : ComponentHall.grow (Squares.edges cs) xs ⊆ Squares.nodes c := by
    intro w hw
    rcases ComponentHall.mem_grow.mp hw with already | ⟨x,hx,step⟩
    · exact inCell already
    · rcases (cell_adjacency unique hc (inCell hx)).mp step with ⟨_,right⟩ | ⟨_,left⟩
      · exact List.mem_append_right _ right
      · exact List.mem_append_left _ left
  constructor
  · exact fun h => stays (stays (fun _ q => (List.mem_singleton.mp q).symm ▸ hu)) h
  · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ l
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ r
    intro hv
    have reach {w : Nat} (first : Adjacent (Squares.edges cs) u w) : w ∈ ComponentHall.grow (Squares.edges cs) [u] :=
      ComponentHall.mem_grow.mpr (Or.inr ⟨u,by simp,first⟩)
    apply ComponentHall.mem_grow.mpr
    rcases List.mem_append.mp hu with ul | ur <;> rcases List.mem_append.mp hv with vl | vr
    · exact Or.inr ⟨b,reach (Or.inl (Squares.edge_mem.mpr ⟨c,hc,ul,hb⟩)),Or.inr (Squares.edge_mem.mpr ⟨c,hc,vl,hb⟩)⟩
    · exact Or.inl (reach (Or.inl (Squares.edge_mem.mpr ⟨c,hc,ul,vr⟩)))
    · exact Or.inl (reach (Or.inr (Squares.edge_mem.mpr ⟨c,hc,vl,ur⟩)))
    · exact Or.inr ⟨a,reach (Or.inr (Squares.edge_mem.mpr ⟨c,hc,ha,ur⟩)),Or.inl (Squares.edge_mem.mpr ⟨c,hc,ha,vr⟩)⟩

private theorem used_exact {g : Instance Nat} {v : Nat} : used g v = true ↔ ∃ w, Adjacent g.2 v w := by
  simp only [used,List.contains_iff_mem,ComponentHall.incident,List.mem_flatMap]
  constructor
  · rintro ⟨⟨x,y⟩,edge,member⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ⟨y,Or.inl edge⟩
    · exact ⟨x,Or.inr edge⟩
  · rintro ⟨w,edge | edge⟩
    · exact ⟨(v,w),edge,by simp⟩
    · exact ⟨(w,v),edge,by simp⟩

private def shortlist (g : Instance Nat) (c : Squares.Cell Nat) : List Nat := g.1.flatten.filter (Squares.nodes c).contains

private theorem root_cell {g : Instance Nat} {cs : List (Squares.Cell Nat)} (graph : g.2 = Squares.edges cs)
    (unique : (cs.flatMap Squares.nodes).Nodup) {c : Squares.Cell Nat} (hc : c ∈ cs) (l : c.1 ≠ []) (r : c.2 ≠ [])
    {u : Nat} (live : u ∈ g.1.flatten) (hu : u ∈ Squares.nodes c) :
    root g u = (shortlist g c).headD 0 ∧ root g u ∈ Squares.nodes c := by
  unfold root
  rw [graph]
  have same : (g.1.flatten.filter (fun w => (close (Squares.edges cs) u).contains w)) = shortlist g c := by
    apply List.filter_congr
    intro w _
    apply Bool.eq_iff_iff.mpr
    simpa only [List.contains_iff_mem] using (close_cell unique hc l r hu : _ ↔ w ∈ Squares.nodes c)
  rw [same]
  have listUsed : u ∈ shortlist g c := List.mem_filter.mpr ⟨live,List.contains_iff_mem.mpr hu⟩
  cases hs : shortlist g c with
  | nil => simp [hs] at listUsed
  | cons n ns =>
    refine ⟨rfl,?_⟩
    have hn : n ∈ shortlist g c := by simp [hs]
    exact List.contains_iff_mem.mp (List.mem_filter.mp hn).2

private theorem side_complement {cs : List (Squares.Cell Nat)} (unique : (cs.flatMap Squares.nodes).Nodup)
    {c : Squares.Cell Nat} (hc : c ∈ cs) {v : Nat} (hv : v ∈ Squares.nodes c) : v ∈ c.2 ↔ v ∉ c.1 := by
  have disjoint := (List.nodup_append.mp ((List.nodup_flatMap.mp unique).1 c hc)).2.2
  exact ⟨fun right left => disjoint _ left _ right rfl,
    fun outside => (List.mem_append.mp hv).resolve_left outside⟩

private theorem phase {g : Instance Nat} {cs : List (Squares.Cell Nat)} (graph : g.2 = Squares.edges cs)
    (unique : (cs.flatMap Squares.nodes).Nodup) {c : Squares.Cell Nat} (hc : c ∈ cs) {u : Nat}
    (uCell : u ∈ Squares.nodes c) (rCell : root g u ∈ Squares.nodes c) :
    (label g u).2 = (c.1.contains u == c.1.contains (root g u)) := by
  apply Bool.eq_iff_iff.mpr
  change (!(adjacent g.2 u (root g u))) = true ↔ (c.1.contains u == c.1.contains (root g u)) = true
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  simp only [ne_eq,adjacent_exact]
  rw [graph,beq_iff_eq,Bool.eq_iff_iff]
  simp only [List.contains_iff_mem]
  rw [cell_adjacency unique hc uCell,side_complement unique hc uCell,side_complement unique hc rCell]
  tauto

theorem checked_of_cells (g : Instance Nat) (cs : List (Squares.Cell Nat)) (unique : (cs.flatMap Squares.nodes).Nodup)
    (nonempty : ∀ c ∈ cs, c.1 ≠ [] ∧ c.2 ≠ []) (graph : g.2 = Squares.edges cs) : checked g = true := by
  apply checked_exact.mpr
  have supported {u : Nat} : used g u = true ↔ ∃ c ∈ cs, u ∈ Squares.nodes c := by
    rw [used_exact,graph]
    constructor
    · rintro ⟨v,forward | backward⟩
      · obtain ⟨c,hc,hu,_⟩ := Squares.edge_mem.mp forward
        exact ⟨c,hc,List.mem_append_left _ hu⟩
      · obtain ⟨c,hc,_,hu⟩ := Squares.edge_mem.mp backward
        exact ⟨c,hc,List.mem_append_right _ hu⟩
    · rintro ⟨c,hc,hu⟩
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (nonempty c hc).1
      obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ (nonempty c hc).2
      rcases List.mem_append.mp hu with ul | ur
      · exact ⟨b,Or.inl (Squares.edge_mem.mpr ⟨c,hc,ul,hb⟩)⟩
      · exact ⟨a,Or.inr (Squares.edge_mem.mpr ⟨c,hc,ha,ur⟩)⟩
  intro u liveU v liveV
  have inCell {c : Squares.Cell Nat} (hc : c ∈ cs) (hu : u ∈ Squares.nodes c) (hv : v ∈ Squares.nodes c) :
      Adjacent g.2 u v ↔ (label g u).2 ≠ (label g v).2 := by
    have ru := root_cell graph unique hc (nonempty c hc).1 (nonempty c hc).2 liveU hu
    have rv := root_cell graph unique hc (nonempty c hc).1 (nonempty c hc).2 liveV hv
    have same := ru.1.trans rv.1.symm
    rw [phase graph unique hc hu ru.2,phase graph unique hc hv rv.2,same,graph,cell_adjacency unique hc hu,
      side_complement unique hc hu,side_complement unique hc hv]
    cases c.1.contains (root g v) <;> simp <;> tauto
  rw [oppositeSides]
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  constructor
  · intro edge
    have liveu : used g u = true := used_exact.mpr ⟨v,edge⟩
    have livev : used g v = true := used_exact.mpr ⟨u,edge.elim Or.inr Or.inl⟩
    obtain ⟨c,hc,hu⟩ := supported.mp liveu
    have hv : v ∈ Squares.nodes c := by
      have relation := (cell_adjacency unique hc hu).mp (graph ▸ edge)
      exact relation.elim (fun e => List.mem_append_right _ e.2) (fun e => List.mem_append_left _ e.2)
    have ru := root_cell graph unique hc (nonempty c hc).1 (nonempty c hc).2 liveU hu
    have rv := root_cell graph unique hc (nonempty c hc).1 (nonempty c hc).2 liveV hv
    exact ⟨⟨⟨liveu,livev⟩,ru.1.trans rv.1.symm⟩,(inCell hc hu hv).mp edge⟩
  · rintro ⟨⟨⟨uUsed,vUsed⟩,same⟩,phases⟩
    obtain ⟨c,hc,hu⟩ := supported.mp uUsed
    obtain ⟨d,hd,hv⟩ := supported.mp vUsed
    have ru := root_cell graph unique hc (nonempty c hc).1 (nonempty c hc).2 liveU hu
    have rv := root_cell graph unique hd (nonempty d hd).1 (nonempty d hd).2 liveV hv
    have shared := one_cell unique hc hd ru.2 (show root g u ∈ Squares.nodes d by rw [show root g u = root g v from same]; exact rv.2)
    subst d
    exact (inCell hc hu hv).mpr phases

theorem checked_of_squares (g : Instance Nat) (shape : Squares.SquareComponents g) : checked g = true := by
  obtain ⟨cs,unique,width,graph⟩ := shape
  apply checked_of_cells g cs unique _ graph
  intro c hc
  obtain ⟨l,r⟩ := width c hc
  exact ⟨fun eq => by simp [eq] at l,fun eq => by simp [eq] at r⟩

end CanonicalResidual.ConflictTransversal.Orientation

#print axioms CanonicalResidual.ConflictTransversal.Orientation.checked_of_squares
