import ResidualCNFParityEliminationFundamentalCyclesNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 4500000
set_option maxRecDepth 11500

def rail (i : Nat) (right : Bool) : List Nat := [0,2*i+(if right then 2 else 1)]

def rim (i : Nat) : List Nat := [2*i+1,2*i+2]

def link (i j : Nat) (flip : Bool) : ParityCNF :=
  [[(rail i true,false),(rail j false,!flip)],[(rail i true,true),(rail j false,flip)]]

def ring (flip : Bool) : ParityCNF :=
  link 0 1 false ++ link 1 2 false ++ link 2 0 flip ++
    ((List.range 3).map fun i => [(rim i,false)])

def labels (i : Nat) : List Nat :=
  [key (1,2*i+2),key (1,2*i+3),key (2*i+2,2*i+3)]

theorem same_support : supportEdges (ring false) = supportEdges (ring true) := by decide +kernel

theorem ring_shape (flip : Bool) : Shape (ring flip) := by
  apply (shapeCheck_exact (ring flip)).mp
  cases flip <;> decide +kernel

/-- All nine physical edges occur, including the rails with a shared central vertex. -/
theorem ring_distinct_edges (flip : Bool) : (supportEdges (ring flip)).length = 9 := by
  cases flip <;> decide +kernel

theorem ring_three_local_equations (flip : Bool) :
    (build (supportEdges (ring flip))).length = 3 ∧
      ∀ r ∈ build (supportEdges (ring flip)),∃ i ∈ List.range 3,
        r.vars.length = 3 ∧ ∀ v ∈ r.vars,v ∈ labels i := by
  cases flip <;> decide +kernel

theorem ring_local_caps (flip : Bool) :
    ∀ block ∈ (Local.layout (prepare (ring flip))).1,
      (Local.piece (prepare (ring flip)) block).1.length = 1 ∧
        (Local.boundary (Local.layout (prepare (ring flip))).2.distinctVars block).length = 2 := by
  cases flip <;> decide +kernel

theorem abstract_ring_feasible :
    TwoSAT.solve (labelFrame (ring false)) = true ∧ TwoSAT.solve (labelFrame (ring true)) = true := by
  decide +kernel

theorem linked_ring_outcomes :
    localRun 1 (ring false) = some true ∧ localRun 1 (ring true) = some false := by
  decide +kernel

theorem global_cap_one_declines : Cycles.run 1 (ring false) = none := by decide +kernel

theorem ring_semantics :
    (∃ a, parityEval (ring false) a = true) ∧ ¬ ∃ a, parityEval (ring true) a = true := by
  refine ⟨(local_exact (ring_shape false) linked_ring_outcomes.1).mp rfl,?_⟩
  intro bad
  exact Bool.noConfusion ((local_exact (ring_shape true) linked_ring_outcomes.2).mpr bad)


def triangleEdges (i : Nat) : List Edge :=
  [(1,2*i+2),(1,2*i+3),(2*i+2,2*i+3)]

private def foldAway (i v : Nat) : Nat :=
  if v = 2*i+2 ∨ v = 2*i+3 then v else 1

private theorem fold_own (i : Nat) {e : Edge} (used : e ∈ triangleEdges i) :
    foldAway i e.1 = e.1 ∧ foldAway i e.2 = e.2 := by
  simp only [triangleEdges,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> simp [foldAway]

private theorem fold_other {i j : Nat} (apart : i ≠ j) {e : Edge} (used : e ∈ triangleEdges j) :
    foldAway i e.1 = foldAway i e.2 := by
  have cl : 1 ≠ 2*i+2 := by omega
  have cr : 1 ≠ 2*i+3 := by omega
  have ll : 2*j+2 ≠ 2*i+2 := by omega
  have lr : 2*j+2 ≠ 2*i+3 := by omega
  have rl : 2*j+3 ≠ 2*i+2 := by omega
  have rr : 2*j+3 ≠ 2*i+3 := by omega
  simp only [triangleEdges,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;>
    simp only [foldAway,cl,cr,ll,lr,rl,rr,or_false,ite_false]

theorem bouquet_path_local (n : Nat) {edges : List Edge} (nd : edges.Nodup)
    (shape : ∀ e ∈ edges, ∃ i < n, e ∈ triangleEdges i)
    {i : Nat} {e : Edge} (used : e ∈ edges) (localEdge : e ∈ triangleEdges i) :
    path (greedyTree edges) e ⊆ triangleEdges i := by
  let tree := greedyTree edges
  let region := tree.filter (triangleEdges i).contains
  have basis : Spanning edges tree := greedyTree_spans nd
  have confined : path tree e ⊆ region := by
    apply path_local_of_retract basis.forest (forest_nodup basis.forest) (basis.path e used)
      (fun _ h => (List.mem_filter.mp h).1) (foldAway i) (fold_own i localEdge)
    intro d hd
    obtain ⟨j,_,scope⟩ := shape d (basis.subset.subset hd)
    by_cases same : i = j
    · subst j
      obtain ⟨one,two⟩ := fold_own i scope
      rw [one,two]
      exact Or.inr (List.mem_filter.mpr ⟨hd,List.contains_iff_mem.mpr scope⟩)
    · exact Or.inl (fold_other same scope)
  exact fun e seen => List.contains_iff_mem.mp (List.mem_filter.mp (confined seen)).2

theorem bouquet_rows_local (n : Nat) {edges : List Edge} (nd : edges.Nodup)
    (shape : ∀ e ∈ edges, ∃ i < n, e ∈ triangleEdges i) :
    ∀ r ∈ build edges, ∃ i < n, r.vars ⊆ labels i := by
  intro r used
  obtain ⟨d,chosen,rfl⟩ := List.mem_map.mp used
  have hd := (List.mem_filter.mp chosen).1
  obtain ⟨i,lt,near⟩ := shape d hd
  have route := bouquet_path_local n nd shape hd near
  refine ⟨i,lt,?_⟩
  intro v hv
  change v ∈ (triangleEdges i).map key
  change v ∈ key d :: (path (greedyTree edges) d).map key at hv
  rcases List.mem_cons.mp hv with rfl | remainder
  · exact List.mem_map_of_mem near
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp remainder
    exact List.mem_map_of_mem (route he)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental.Controls
