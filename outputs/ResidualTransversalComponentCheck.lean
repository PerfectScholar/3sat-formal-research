import ResidualTransversalComponentHall

/-! Three adjacency expansions detect precisely whether each component has at most three vertices. -/
namespace CanonicalResidual.ConflictTransversal.ComponentHall

open CanonicalResidual.ConflictTransversal

def reached (edges : Edges) (vertices : List Nat) : List Nat :=
  (edges.filter (fun e => vertices.contains e.1)).map Prod.snd ++
    (edges.filter (fun e => vertices.contains e.2)).map Prod.fst

def grow (edges : Edges) (vertices : List Nat) : List Nat := (vertices ++ reached edges vertices).dedup

theorem mem_grow {edges : Edges} {vertices : List Nat} {v : Nat} : v ∈ grow edges vertices ↔
    v ∈ vertices ∨ ∃ u ∈ vertices, Adjacent edges u v := by
  simp only [grow,List.mem_dedup,List.mem_append]
  constructor
  · rintro (here | farther)
    · exact Or.inl here
    · rcases List.mem_append.mp farther with left | right
      · obtain ⟨⟨u,w⟩,used,eq⟩ := List.mem_map.mp left
        have same : w = v := eq
        subst w
        obtain ⟨edge,start⟩ := List.mem_filter.mp used
        exact Or.inr ⟨u,List.contains_iff_mem.mp start,Or.inl edge⟩
      · obtain ⟨⟨w,u⟩,used,eq⟩ := List.mem_map.mp right
        have same : w = v := eq
        subst w
        obtain ⟨edge,start⟩ := List.mem_filter.mp used
        exact Or.inr ⟨u,List.contains_iff_mem.mp start,Or.inr edge⟩
  · rintro (here | ⟨u,start,left | right⟩)
    · exact Or.inl here
    · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨(u,v),
        List.mem_filter.mpr ⟨left,List.contains_iff_mem.mpr start⟩,rfl⟩))
    · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨(v,u),
        List.mem_filter.mpr ⟨right,List.contains_iff_mem.mpr start⟩,rfl⟩))

private def Closed (edges : Edges) (vertices : List Nat) : Prop :=
  ∀ u ∈ vertices, ∀ v, Adjacent edges u v → v ∈ vertices

private theorem grow_includes (edges : Edges) (vertices : List Nat) : vertices ⊆ grow edges vertices :=
  fun _ used => mem_grow.mpr (Or.inl used)

private theorem grow_nodup (edges : Edges) (vertices : List Nat) : (grow edges vertices).Nodup :=
  List.nodup_dedup _

private theorem grow_within {edges : Edges} {vertices target : List Nat} (included : vertices ⊆ target)
    (closed : Closed edges target) : grow edges vertices ⊆ target := by
  intro v used
  rcases mem_grow.mp used with here | ⟨u,start,edge⟩
  · exact included here
  · exact closed u (included start) v edge

private theorem grow_closed {edges : Edges} {vertices : List Nat} (closed : Closed edges vertices) :
    Closed edges (grow edges vertices) := by
  intro u used v edge
  have subset := grow_within (fun (_ : Nat) h => h) closed
  exact grow_includes edges vertices (closed u (subset used) v edge)

private theorem closed_of_equal_size {edges : Edges} {vertices : List Nat} (unique : vertices.Nodup)
    (size : vertices.length = (grow edges vertices).length) : Closed edges vertices := by
  have subset : vertices.toFinset ⊆ (grow edges vertices).toFinset :=
    fun _ used => List.mem_toFinset.mpr (grow_includes edges vertices (List.mem_toFinset.mp used))
  have cardinal : (grow edges vertices).toFinset.card ≤ vertices.toFinset.card := by
    rw [List.toFinset_card_of_nodup (grow_nodup ..),List.toFinset_card_of_nodup unique,← size]
  have stable := Finset.eq_of_subset_of_card_le subset cardinal
  intro u here v edge
  have new : v ∈ grow edges vertices := mem_grow.mpr (Or.inr ⟨u,here,edge⟩)
  apply List.mem_toFinset.mp
  rw [stable]
  exact List.mem_toFinset.mpr new

def ball (edges : Edges) (source : Nat) : List Nat := grow edges (grow edges (grow edges [source]))

theorem ball_exact (edges : Edges) (source : Nat) : (ball edges source).length ≤ 3 ↔
    ∃ vertices : List Nat, source ∈ vertices ∧ vertices.length ≤ 3 ∧
      ∀ u ∈ vertices, ∀ v, Adjacent edges u v → v ∈ vertices := by
  constructor
  · intro small
    let start := [source]
    let first := grow edges start
    let second := grow edges first
    let third := grow edges second
    have one : start.length = 1 := rfl
    have startNodup : start.Nodup := by simp [start]
    have firstNodup : first.Nodup := grow_nodup ..
    have secondNodup : second.Nodup := grow_nodup ..
    have beyondStart := grow_includes edges start
    have beyondFirst := grow_includes edges first
    have beyondSecond := grow_includes edges second
    have a : start.length ≤ first.length := startNodup.length_le_of_subset beyondStart
    have b : first.length ≤ second.length := firstNodup.length_le_of_subset beyondFirst
    have c : second.length ≤ third.length := secondNodup.length_le_of_subset beyondSecond
    have size : third.length ≤ 3 := small
    have steady : start.length = first.length ∨ first.length = second.length ∨ second.length = third.length := by omega
    refine ⟨third,beyondSecond (beyondFirst (beyondStart List.mem_cons_self)),size,?_⟩
    rcases steady with eq | eq | eq
    · exact grow_closed (grow_closed (grow_closed (closed_of_equal_size startNodup eq)))
    · exact grow_closed (grow_closed (closed_of_equal_size firstNodup eq))
    · exact grow_closed (closed_of_equal_size secondNodup eq)
  · rintro ⟨vertices,here,small,closed⟩
    have start : [source] ⊆ vertices := fun _ used => (List.mem_singleton.mp used).symm ▸ here
    have included : ball edges source ⊆ vertices := grow_within (grow_within (grow_within start closed) closed) closed
    exact ((grow_nodup ..).length_le_of_subset included).trans small

def incident (edges : Edges) : List Nat := edges.flatMap fun e => [e.1,e.2]

private theorem adjacent_incident {edges : Edges} {u v : Nat} (adjacent : Adjacent edges u v) : u ∈ incident edges := by
  rcases adjacent with left | right
  · exact List.mem_flatMap.mpr ⟨(u,v),left,by simp⟩
  · exact List.mem_flatMap.mpr ⟨(v,u),right,by simp⟩

def smallCheck (edges : Edges) : Bool := (incident edges).all fun v => decide ((ball edges v).length ≤ 3)

theorem smallCheck_exact (g : Instance Nat) : smallCheck g.2 = true ↔ SmallComponents g := by
  simp only [smallCheck,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro checks v
    by_cases used : v ∈ incident g.2
    · exact (ball_exact g.2 v).mp (checks v used)
    · refine ⟨[v],by simp,by simp,?_⟩
      intro u here w edge
      have same := List.mem_singleton.mp here
      subst u
      exact (used (adjacent_incident edge)).elim
  · intro small v _
    exact (ball_exact g.2 v).mpr (small v)

def triples (B : List (List Nat)) : Bool := B.all fun row => decide (row.length = 3)

def uniqueVertices (B : List (List Nat)) : Bool := decide (B.flatten.dedup.length = B.flatten.length)

def loopless (edges : Edges) : Bool := edges.all fun e => e.1 != e.2

structure Fits (g : Instance Nat) : Prop where
  width : ∀ B ∈ g.1, B.length = 3
  partition : g.1.flatten.Nodup
  noLoop : ∀ v, (v,v) ∉ g.2
  small : SmallComponents g

def shape (g : Instance Nat) : Bool := (triples g.1 && uniqueVertices g.1) && (loopless g.2 && smallCheck g.2)

private theorem unique_exact (B : List (List Nat)) : uniqueVertices B = true ↔ B.flatten.Nodup := by
  simp only [uniqueVertices,decide_eq_true_eq]
  exact ⟨fun equal => List.dedup_eq_self.mp ((List.dedup_sublist _).eq_of_length equal),
    fun unique => congrArg List.length (List.dedup_eq_self.mpr unique)⟩

private theorem loopless_exact (edges : Edges) : loopless edges = true ↔ ∀ v, (v,v) ∉ edges := by
  simp only [loopless,List.all_eq_true,bne_iff_ne]
  constructor
  · exact fun checks v used => checks _ used rfl
  · rintro checks ⟨v,w⟩ used same
    change v = w at same
    subst w
    exact checks v used

theorem shape_exact (g : Instance Nat) : shape g = true ↔ Fits g := by
  simp only [shape,Bool.and_eq_true,triples,List.all_eq_true,decide_eq_true_eq,unique_exact,loopless_exact,smallCheck_exact]
  exact ⟨fun ⟨⟨width,partition⟩,noLoop,small⟩ => ⟨width,partition,noLoop,small⟩,
    fun fits => ⟨⟨fits.width,fits.partition⟩,fits.noLoop,fits.small⟩⟩

theorem shape_sat (g : Instance Nat) (fits : Fits g) : HasTransversal g :=
  independentTransversal_of_components g 3 (by decide) fits.width fits.partition fits.noLoop fits.small

end CanonicalResidual.ConflictTransversal.ComponentHall

#print axioms CanonicalResidual.ConflictTransversal.ComponentHall.ball_exact
#print axioms CanonicalResidual.ConflictTransversal.ComponentHall.shape_exact
#print axioms CanonicalResidual.ConflictTransversal.ComponentHall.shape_sat
