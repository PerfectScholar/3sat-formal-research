import ResidualAffinePackingThreshold
import ResidualBinaryOmissionGraphHardness

namespace CanonicalResidual.AffineBinaryCover.PackingThreshold.GraphPacking

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open ParityMajorityCover (Vector)
open CanonicalResidual.SeedAutarky.OmissionGraph (simpleEdges)

set_option maxHeartbeats 3400000
set_option maxRecDepth 15000

abbrev Edge := Nat × Nat

def vertexName (v : Nat) : Nat := 2*v

def edgeName (e : Edge) : Nat := 2*Nat.pair e.1 e.2+1

def vertexRow (v : Nat) : Eqn := ⟨[vertexName v,vertexName v],false⟩

def edgeRow (e : Edge) : Eqn := ⟨[edgeName e,vertexName e.1,vertexName e.2],false⟩

def board (g : Graph) : Equations :=
  g.vertices.map vertexRow ++ (simpleEdges g).map edgeRow

def reduce (x : IndependentSetInstance) : Input := (board x.graph,x.m)

private theorem endpoints {g : Graph} {e : Edge} (live : e ∈ simpleEdges g) :
    e.1 ∈ g.vertices ∧ e.2 ∈ g.vertices :=
  (VertexCover.mem_declaredEdges.mp (List.mem_filter.mp live).1).2

private theorem adjacency {g : Graph} {e : Edge} (live : e ∈ simpleEdges g) :
    g.toSimpleGraph.Adj e.1 e.2 := by
  obtain ⟨seen,distinct⟩ := List.mem_filter.mp live
  exact Graph.toSimpleGraph_adj.mpr
    ⟨bne_iff_ne.mp distinct,Or.inl (VertexCover.mem_declaredEdges.mp seen).1⟩

private theorem adjacency_edges {g : Graph} {u v : Nat} (hu : u ∈ g.vertices) (hv : v ∈ g.vertices)
    (edge : g.toSimpleGraph.Adj u v) : (u,v) ∈ simpleEdges g ∨ (v,u) ∈ simpleEdges g := by
  obtain ⟨apart,uv | vu⟩ := Graph.toSimpleGraph_adj.mp edge
  · exact Or.inl (List.mem_filter.mpr ⟨VertexCover.mem_declaredEdges.mpr ⟨uv,hu,hv⟩,bne_iff_ne.mpr apart⟩)
  · exact Or.inr (List.mem_filter.mpr ⟨VertexCover.mem_declaredEdges.mpr ⟨vu,hv,hu⟩,bne_iff_ne.mpr apart.symm⟩)

theorem board_homogeneous (g : Graph) : Homogeneous (board g) := by
  intro r hr
  rcases List.mem_append.mp hr with v | e
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
    rfl
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
    rfl

theorem board_width (g : Graph) : ∀ e ∈ board g, e.vars.length ≤ 3 := by
  intro e he
  rcases List.mem_append.mp he with v | r
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
    change 2 ≤ 3
    decide
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp r
    exact le_rfl

private theorem vertex_label {g : Graph} {v : Nat} (hv : v ∈ g.vertices) :
    vertexName v ∈ XORSAT.labels (board g) :=
  XORSAT.mem_labels.mpr ⟨vertexRow v,List.mem_append_left _ (List.mem_map_of_mem hv),by simp [vertexRow]⟩

private theorem edge_label {g : Graph} {e : Edge} (he : e ∈ simpleEdges g) :
    edgeName e ∈ XORSAT.labels (board g) :=
  XORSAT.mem_labels.mpr ⟨edgeRow e,List.mem_append_right _ (List.mem_map_of_mem he),by simp [edgeRow]⟩

private theorem label_cases {g : Graph} {a : Nat} (ha : a ∈ XORSAT.labels (board g)) :
    (∃ v ∈ g.vertices, a = vertexName v) ∨ (∃ e ∈ simpleEdges g, a = edgeName e) := by
  obtain ⟨r,seen,where'⟩ := XORSAT.mem_labels.mp ha
  rcases List.mem_append.mp seen with vert | edged
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp vert
    exact Or.inl ⟨v,hv,by simpa [vertexRow] using where'⟩
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp edged
    have options : a = edgeName e ∨ a = vertexName e.1 ∨ a = vertexName e.2 := by
      simpa [edgeRow] using where'
    rcases options with eq | eq | eq
    · exact Or.inr ⟨e,he,eq⟩
    · exact Or.inl ⟨e.1,(endpoints he).1,eq⟩
    · exact Or.inl ⟨e.2,(endpoints he).2,eq⟩

def spread (g : Graph) (f : Nat → Bool) (v : Nat) : Bool :=
  if v ∈ XORSAT.labels (board g) then
    if v%2 = 0 then f (v/2)
    else let e := Nat.unpair (v/2); f e.1 + f e.2
  else false

theorem spread_vertex {g : Graph} {v : Nat} (f : Nat → Bool) (hv : v ∈ g.vertices) :
    spread g f (vertexName v) = f v := by
  unfold spread
  rw [ite_eq_left (vertex_label hv),ite_eq_left (show vertexName v % 2 = 0 by unfold vertexName; omega)]
  rw [show vertexName v / 2 = v by unfold vertexName; omega]

theorem spread_edge {g : Graph} {e : Edge} (f : Nat → Bool) (he : e ∈ simpleEdges g) :
    spread g f (edgeName e) = f e.1 + f e.2 := by
  unfold spread
  rw [ite_eq_left (edge_label he),ite_eq_right (show edgeName e % 2 ≠ 0 by unfold edgeName; omega)]
  rw [show edgeName e / 2 = Nat.pair e.1 e.2 by unfold edgeName; omega,Nat.unpair_pair]

private theorem spread_scoped (g : Graph) (f : Nat → Bool) : Scoped (board g) (spread g f) := by
  intro n off
  exact ite_eq_right off

theorem spread_holds (g : Graph) (f : Nat → Bool) : (board g).Holds (spread g f) := by
  intro r used
  have cancel (b : Bool) : b + b = false := by cases b <;> rfl
  rcases List.mem_append.mp used with vert | edged
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp vert
    change spread g f (vertexName v) + (spread g f (vertexName v) + (0 : Bool)) = false
    rw [add_zero]
    exact cancel _
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp edged
    change spread g f (edgeName e) +
      (spread g f (vertexName e.1) + (spread g f (vertexName e.2) + (0 : Bool))) = false
    rw [add_zero,spread_edge f he,spread_vertex f (endpoints he).1,spread_vertex f (endpoints he).2]
    exact cancel _

theorem edge_value {g : Graph} {a : Nat → Bool} {e : Edge} (he : e ∈ simpleEdges g)
    (ha : (board g).Holds a) : a (edgeName e) = a (vertexName e.1) + a (vertexName e.2) := by
  have law := ha (edgeRow e) (List.mem_append_right _ (List.mem_map_of_mem he))
  change a (edgeName e) + (a (vertexName e.1) + (a (vertexName e.2) + (0 : Bool))) = false at law
  rw [add_zero] at law
  have same (x y : Bool) : x + y = false → x = y := by cases x <;> cases y <;> decide
  exact same _ _ law

private theorem active_vertex {g : Graph} {a : Nat → Bool}
    (ha : (board g).Holds a) (scope : Scoped (board g) a) (nonzero : ∃ n, a n = true) :
    ∃ v ∈ g.vertices, a (vertexName v) = true := by
  obtain ⟨n,hn⟩ := nonzero
  have yes : n ∈ XORSAT.labels (board g) := by
    by_contra no
    exact Bool.false_ne_true ((scope n no).symm.trans hn)
  rcases label_cases yes with ⟨v,hv,rfl⟩ | ⟨e,he,rfl⟩
  · exact ⟨v,hv,hn⟩
  · rw [edge_value he ha] at hn
    cases eq : a (vertexName e.1) with
    | true => exact ⟨e.1,(endpoints he).1,eq⟩
    | false =>
      have left (x : Bool) : false + x = x := by cases x <;> rfl
      rw [eq,left] at hn
      exact ⟨e.2,(endpoints he).2,hn⟩

private def singleton (g : Graph) (v : Nat) : Nat → Bool := spread g (· == v)

private theorem binary_incident (e : Edge) (v : Nat)
    (h : (e.1 == v) + (e.2 == v) = true) : v = e.1 ∨ v = e.2 := by
  by_contra! no
  rw [beq_eq_false_iff_ne.mpr (Ne.symm no.1),beq_eq_false_iff_ne.mpr (Ne.symm no.2)] at h
  contradiction

private theorem independent_separate {g : Graph} {u v : Nat}
    (ne : u ≠ v) (no : ¬ g.toSimpleGraph.Adj u v) :
    Separate (singleton g u) (singleton g v) := by
  intro n both
  have used : n ∈ XORSAT.labels (board g) := by
    by_contra off
    exact Bool.false_ne_true ((spread_scoped g _ n off).symm.trans both.1)
  rcases label_cases used with ⟨w,hw,rfl⟩ | ⟨e,he,rfl⟩
  · have wu := beq_iff_eq.mp ((spread_vertex (· == u) hw).symm.trans both.1)
    have wv := beq_iff_eq.mp ((spread_vertex (· == v) hw).symm.trans both.2)
    exact ne (wu.symm.trans wv)
  · have xu := binary_incident e u ((spread_edge (· == u) he).symm.trans both.1)
    have xv := binary_incident e v ((spread_edge (· == v) he).symm.trans both.2)
    rcases xu with rfl | rfl <;> rcases xv with rfl | rfl
    · exact ne rfl
    · exact no (adjacency he)
    · exact no (adjacency he).symm
    · exact ne rfl

private theorem separate_forbids_edge {g : Graph} {a b : Nat → Bool}
    (ha : (board g).Holds a) (hb : (board g).Holds b) (sep : Separate a b)
    {e : Edge} (he : e ∈ simpleEdges g)
    (x : a (vertexName e.1) = true) (y : b (vertexName e.2) = true) : False := by
  have bx : b (vertexName e.1) = false :=
    Bool.eq_false_iff.mpr (fun h => sep _ ⟨x,h⟩)
  have ay : a (vertexName e.2) = false :=
    Bool.eq_false_iff.mpr (fun h => sep _ ⟨h,y⟩)
  have ca := edge_value he ha
  have cb := edge_value he hb
  rw [x,ay] at ca
  rw [bx,y] at cb
  exact sep (edgeName e) ⟨ca,cb⟩

theorem family_exact (g : Graph) (m : Nat) :
    Family (board g) m ↔ (⟨g,m⟩ : IndependentSetInstance) ∈ IndependentSet := by
  classical
  rw [mem_IndependentSet_iff]
  constructor
  · rintro ⟨f,valid,sep⟩
    have witnesses (i : Fin m) := active_vertex (valid i).1 (valid i).2.1 (valid i).2.2
    choose v inside marks using witnesses
    have inj : Function.Injective v := by
      intro i j same
      by_contra different
      exact sep i j different _ ⟨marks i,same.symm ▸ marks j⟩
    let s := Finset.univ.image v
    refine ⟨s,?_,(SimpleGraph.isNIndepSet_iff ..).mpr ⟨?_,?_⟩⟩
    · intro w hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      exact inside i
    · intro u hu v' hv different edge
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      have neq : i ≠ j := fun eq => different (congrArg v eq)
      rcases adjacency_edges (inside i) (inside j) edge with ij | ji
      · exact separate_forbids_edge (valid i).1 (valid j).1 (sep i j neq) ij (marks i) (marks j)
      · exact separate_forbids_edge (valid j).1 (valid i).1 (sep j i neq.symm) ji (marks j) (marks i)
    · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  · rintro ⟨s,inside,known⟩
    obtain ⟨notAdj,card⟩ := (SimpleGraph.isNIndepSet_iff ..).mp known
    let pick : Fin m ≃ ↥s := (Fintype.equivFinOfCardEq (by simpa using card)).symm
    refine ⟨fun i => singleton g (pick i).val,?_,?_⟩
    · intro i
      let u := (pick i).val
      have live := inside u (pick i).property
      refine ⟨spread_holds g _,spread_scoped g _,vertexName u,?_⟩
      change singleton g u (vertexName u) = true
      rw [show singleton g u (vertexName u) = (u == u) from spread_vertex _ live,beq_self_eq_true]
    · intro i j apart
      have ne : (pick i).val ≠ (pick j).val := fun eq => apart (pick.injective (Subtype.ext eq))
      exact independent_separate ne (notAdj (pick i).property (pick j).property ne)

theorem reduce_exact (x : IndependentSetInstance) : reduce x ∈ Packing ↔ x ∈ IndependentSet :=
  (pack_exact (board_homogeneous x.graph)).trans (family_exact x.graph x.m)

theorem optimal_card (g : Graph) (s : Finset (Vector (Slots (board g)))) (opt : Optimal (direction (board g)) s) :
    s.card = g.indepNum := by
  apply le_antisymm
  · apply Graph.le_indepNum_iff.mpr
    exact (reduce_exact ⟨g,s.card⟩).mp ⟨board_homogeneous g,s,opt.blocks,opt.inside,rfl⟩
  · obtain ⟨_,t,ht,sub,size⟩ := (reduce_exact ⟨g,g.indepNum⟩).mpr g.indepNum_mem_IndependentSet
    change t.card = g.indepNum at size
    rw [← size]
    exact opt.maximal t ht sub

end CanonicalResidual.AffineBinaryCover.PackingThreshold.GraphPacking
