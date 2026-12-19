import ResidualConflictTransversalCases

/-! Removing one edge from the three-square obstruction gives a forced selection. -/
namespace CanonicalResidual.ConflictTransversal.Padding

open CanonicalResidual.ConflictTransversal

def opened : Edges := threeSquares.tail

def links : Edges := (0,12) :: opened

theorem opened_forces {pick : Nat → Bool} (blocks : Meets pick fourBlocks)
    (independent : Independent pick opened) : pick 0 = true ∧ pick 2 = true := by
  by_contra missing
  apply threeSquares_noTransversal
  refine ⟨pick,blocks,?_⟩
  intro edge used selected
  change edge ∈ (0,2) :: opened at used
  rcases List.mem_cons.mp used with rfl | rest
  · apply Bool.eq_false_iff.mpr
    intro right
    exact missing ⟨selected,right⟩
  · exact independent _ rest selected

theorem padding_forbidden {pick : Nat → Bool} (blocks : Meets pick fourBlocks)
    (independent : Independent pick links) : pick 12 = false := by
  have on := (opened_forces blocks (fun e used => independent e (List.mem_cons_of_mem _ used))).1
  exact independent (0,12) List.mem_cons_self on

def witness (v : Nat) : Bool := ([0,2,6,7] : List Nat).contains v

theorem witness_meets : Meets witness fourBlocks := by
  unfold Meets
  decide

theorem witness_independent : Independent witness links := by
  unfold Independent
  decide

theorem link_endpoints : ∀ e ∈ links, e.1 < 13 ∧ e.2 < 13 := by decide

theorem link_loopless : ∀ e ∈ links, e.1 ≠ e.2 := by decide

theorem component_nodes : fourBlocks.flatten.Nodup := by decide

theorem local_width : ∀ B ∈ fourBlocks, B.length = 3 := threeSquares_exactThree

theorem link_covered : ∀ e ∈ links,
    (e.1 = 12 ∨ e.1 ∈ fourBlocks.flatten) ∧ (e.2 = 12 ∨ e.2 ∈ fourBlocks.flatten) := by decide

def neighborsWithin (edges : Edges) (n v : Nat) : List Nat := (List.range n).filter
  (fun w => edges.contains (v,w) || edges.contains (w,v))

theorem finite_degree (edges : Edges) (n : Nat) (endpoints : ∀ e ∈ edges, e.1 < n ∧ e.2 < n)
    (check : ∀ v ∈ List.range n, (neighborsWithin edges n v).length ≤ 2) : TwoNeighbors (fourBlocks,edges) := by
  intro v
  have cover : ∀ w, Adjacent edges v w → w ∈ neighborsWithin edges n v := by
    intro w adj
    have bounded := adj.elim (fun h => (endpoints _ h).2) (fun h => (endpoints _ h).1)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr bounded,
      by simpa only [Adjacent,Bool.or_eq_true,List.contains_iff_mem] using adj⟩
  refine ⟨neighborsWithin edges n v,?_,cover⟩
  by_cases inside : v < n
  · exact check v (List.mem_range.mpr inside)
  · have empty : neighborsWithin edges n v = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro w _
      simp only [Bool.or_eq_true,List.contains_iff_mem]
      intro hit
      exact hit.elim (fun h => inside (endpoints _ h).1) (fun h => inside (endpoints _ h).2)
    simp [empty]

theorem link_degree : TwoNeighbors (fourBlocks,links) := finite_degree links 13 link_endpoints (by decide)

private def localComponent (v : Nat) : List Nat :=
  if v < 4 || v == 12 then [0,1,2,3,12] else if v < 8 then [4,5,6,7] else [8,9,10,11]

theorem finite_components (edges : Edges) (n limit : Nat) (nonzero : 1 ≤ limit)
    (endpoints : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) (groupOf : Nat → List Nat)
    (check : ∀ u ∈ List.range n, u ∈ groupOf u ∧ (groupOf u).length ≤ limit ∧
      (∀ e ∈ edges, (e.1 ∈ groupOf u → e.2 ∈ groupOf u) ∧ (e.2 ∈ groupOf u → e.1 ∈ groupOf u)))
    (v : Nat) : ∃ group : List Nat, v ∈ group ∧ group.length ≤ limit ∧
      ∀ x ∈ group, ∀ y, Adjacent edges x y → y ∈ group := by
  by_cases inside : v < n
  · obtain ⟨self,size,closed⟩ := check v (List.mem_range.mpr inside)
    refine ⟨groupOf v,self,size,fun x used y adj => ?_⟩
    exact adj.elim (fun h => (closed _ h).1 used) (fun h => (closed _ h).2 used)
  · refine ⟨[v],by simp,nonzero,?_⟩
    intro x used y adjacent
    have same := List.mem_singleton.mp used
    subst x
    exact (inside (adjacent.elim (fun h => (endpoints _ h).1) (fun h => (endpoints _ h).2))).elim

theorem link_components (v : Nat) : ∃ group : List Nat, v ∈ group ∧ group.length ≤ 5 ∧
    ∀ x ∈ group, ∀ y, Adjacent links x y → y ∈ group :=
  finite_components links 13 5 (by decide) link_endpoints localComponent (by decide) v

end CanonicalResidual.ConflictTransversal.Padding

#print axioms CanonicalResidual.ConflictTransversal.Padding.opened_forces
#print axioms CanonicalResidual.ConflictTransversal.Padding.padding_forbidden
#print axioms CanonicalResidual.ConflictTransversal.Padding.link_degree
#print axioms CanonicalResidual.ConflictTransversal.Padding.link_components
