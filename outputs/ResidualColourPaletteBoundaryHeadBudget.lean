import ResidualColourPaletteBoundarySharedHeadNative
import CslibFrontier.Computability.Complexity.Problems.VertexCover.Approximation

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.HeadBudget

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open SharedHead (Head tailAt views fitsHead)

set_option maxRecDepth 6500
set_option maxHeartbeats 1100000

abbrev Graph := Cslib.Complexity.Graph
abbrev Edge := Nat × Nat
abbrev Packet := Head × List (Literal Nat)

def Covers (f : CNF Nat) (keys : Finset Head) : Prop :=
  ∀ r ∈ f,∃ k ∈ keys,(tailAt k r).isSome = true

def HasBudget (f : CNF Nat) (k : Nat) : Prop :=
  ∃ keys : Finset Head,Covers f keys ∧ keys.card ≤ k

def marker : Literal Nat := (0,true)
def vertex (n : Nat) : Literal Nat := (n+1,true)
def anchored (n : Nat) : Head := (marker,vertex n)
def edgeRow (e : Edge) : Clause Nat := [marker,vertex e.1,vertex e.2]

def edges (g : Graph) : List Edge := (VertexCover.declaredEdges g).filter fun e => e.1 != e.2
def input (g : Graph) : CNF Nat := (edges g).map edgeRow

private theorem edges_mem {g : Graph} {e : Edge} :
    e ∈ edges g ↔ e ∈ g.edges ∧ e.1 ∈ g.vertices ∧ e.2 ∈ g.vertices ∧ e.1 ≠ e.2 := by
  simp [edges,VertexCover.mem_declaredEdges,and_assoc]

private theorem covers_edges_iff {g : Graph} {S : Finset Nat} :
    (∀ e ∈ edges g,e.1 ∈ S ∨ e.2 ∈ S) ↔
      ∀ u ∈ g.vertices,∀ v ∈ g.vertices,g.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S := by
  constructor
  · intro h u hu v hv adj
    rcases Cslib.Complexity.Graph.toSimpleGraph_adj.mp adj with ⟨sep,one|two⟩
    · exact h (u,v) (edges_mem.mpr ⟨one,hu,hv,sep⟩)
    · exact (h (v,u) (edges_mem.mpr ⟨two,hv,hu,sep.symm⟩)).symm
  · intro h e he
    obtain ⟨row,u,v,sep⟩ := edges_mem.mp he
    exact h e.1 u e.2 v (Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨sep,.inl row⟩)

private def charge (k : Head) : Nat := if k.1.1 = 0 then k.2.1-1 else k.1.1-1

private theorem anchor_matches (e : Edge) :
    (tailAt (anchored e.1) (edgeRow e)).isSome = true ∧
      (tailAt (anchored e.2) (edgeRow e)).isSome = true := by
  constructor
  · simp [tailAt,views,edgeRow,anchored,fitsHead]
  · by_cases equal : e.1 = e.2 <;> simp [tailAt,views,edgeRow,anchored,fitsHead,vertex,marker,equal]

private theorem charge_matches {e : Edge} {k : Head} (hit : (tailAt k (edgeRow e)).isSome = true) :
    charge k = e.1 ∨ charge k = e.2 := by
  have nonempty : ((views (edgeRow e)).find? (fitsHead k)).isSome = true := by simpa [tailAt] using hit
  obtain ⟨v,seen⟩ := Option.isSome_iff_exists.mp nonempty
  have row := List.mem_of_find?_eq_some seen
  have matchHead := List.find?_some seen
  have shape : v.1 = k ∨ (v.1.2,v.1.1) = k := by
    simpa only [fitsHead,Bool.or_eq_true,beq_iff_eq] using matchHead
  simp only [views,edgeRow,List.mem_cons,List.not_mem_nil,or_false] at row
  rcases row with rfl | rfl | rfl <;> rcases shape with rfl | rfl <;>
    simp [charge,marker,vertex]

theorem budget_iff_vertex_cover (g : Graph) (k : Nat) :
    HasBudget (input g) k ↔ ∃ S : Finset Nat,(∀ v ∈ S,v ∈ g.vertices) ∧
      (∀ u ∈ g.vertices,∀ v ∈ g.vertices,g.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
      S.card ≤ k := by
  classical
  constructor
  · rintro ⟨keys,covered,small⟩
    let S := (keys.image charge).filter fun v => v ∈ g.vertices
    refine ⟨S,fun _ hv => (Finset.mem_filter.mp hv).2,covers_edges_iff.mp ?_,
      (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans small)⟩
    intro e he
    obtain ⟨k,hk,matched⟩ := covered (edgeRow e) (List.mem_map_of_mem he)
    have chargeHere := charge_matches matched
    obtain ⟨_,u,v,_⟩ := edges_mem.mp he
    exact chargeHere.elim
      (fun h => .inl (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k,hk,h⟩,u⟩))
      (fun h => .inr (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k,hk,h⟩,v⟩))
  · rintro ⟨S,_,valid,small⟩
    refine ⟨S.image anchored,?_,Finset.card_image_le.trans small⟩
    intro r used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    rcases covers_edges_iff.mpr valid e he with u | v
    · exact ⟨anchored e.1,Finset.mem_image_of_mem _ u,(anchor_matches e).1⟩
    · exact ⟨anchored e.2,Finset.mem_image_of_mem _ v,(anchor_matches e).2⟩

theorem input_all_true (g : Graph) : (input g).eval (fun _ => true) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
  rfl

def endpoint (S : List Nat) (e : Edge) : Nat := if S.contains e.1 then e.1 else e.2
def tail (S : List Nat) (e : Edge) : Literal Nat := if S.contains e.1 then vertex e.2 else vertex e.1

def packet (S : List Nat) (E : List Edge) (v : Nat) : Packet :=
  (anchored v, (E.filter fun e => endpoint S e == v).map (tail S))

def rawPackets (g : Graph) : List Packet :=
  (VertexCover.approxCover g).map (packet (VertexCover.approxCover g) (edges g))

def allocate (g : Graph) : List Packet :=
  (rawPackets g).filter fun p => !p.2.isEmpty

def rows (p : Packet) : CNF Nat := p.2.map fun t => [p.1.1,p.1.2,t]

def packetCNF (P : List Packet) : CNF Nat := P.flatMap rows

theorem packet_eval (P : List Packet) (a : Nat → Bool) :
    (packetCNF P).eval a = true ↔
      ∀ p ∈ P,∀ t ∈ p.2,(p.1.1.eval a || p.1.2.eval a || t.eval a) = true := by
  simp [packetCNF,rows,CNF.eval_flatMap_eq_true_iff,CNF.eval_map_eq_true_iff,Clause.eval_cons,Bool.or_assoc]

private theorem endpoint_in {g : Graph} {e : Edge} (he : e ∈ edges g) :
    endpoint (VertexCover.approxCover g) e ∈ VertexCover.approxCover g := by
  obtain ⟨row,u,v,sep⟩ := edges_mem.mp he
  have cov := VertexCover.isCover_approxCover g _ u _ v (Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨sep,.inl row⟩)
  cases h : (VertexCover.approxCover g).contains e.1 with
  | false =>
    have notIn : e.1 ∉ VertexCover.approxCover g := by simpa [List.contains_iff_mem] using h
    simpa [endpoint,List.contains_iff_mem,notIn] using cov.resolve_left notIn
  | true => simpa only [endpoint,h,ite_true] using List.contains_iff_mem.mp h

private theorem edge_eval (S : List Nat) (e : Edge) (a : Nat → Bool) :
    (edgeRow e).eval a = (marker.eval a || (vertex (endpoint S e)).eval a || (tail S e).eval a) := by
  by_cases h : e.1 ∈ S <;>
    simp [edgeRow,Clause.eval_cons,endpoint,tail,h,Bool.or_assoc]
  rw [Bool.or_comm (Literal.eval a (vertex e.1)) (Literal.eval a (vertex e.2))]

theorem allocation_eval (g : Graph) (a : Nat → Bool) :
    (input g).eval a = true ↔ (packetCNF (allocate g)).eval a = true := by
  rw [packet_eval]
  constructor
  · intro h p hp t ht
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
    obtain ⟨e,found,rfl⟩ := List.mem_map.mp ht
    obtain ⟨he,eq⟩ := List.mem_filter.mp found
    have key : endpoint (VertexCover.approxCover g) e = v := beq_iff_eq.mp eq
    have sourceYes := (CNF.eval_eq_true_iff ..).mp h _ (List.mem_map_of_mem he)
    rw [edge_eval (VertexCover.approxCover g) e a,key] at sourceYes
    exact sourceYes
  · intro all
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    let S := VertexCover.approxCover g
    let v := endpoint S e
    have row : tail S e ∈ (packet S (edges g) v).2 :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨he,beq_self_eq_true v⟩)
    have seen : ((packet S (edges g) v).2).isEmpty = false := by
      cases h : (packet S (edges g) v).2 with
      | nil =>
        rw [h] at row
        exact (List.not_mem_nil row).elim
      | cons t ts => rfl
    have used : packet S (edges g) v ∈ allocate g :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem (endpoint_in he),by simp only [seen,Bool.not_false]⟩
    exact (edge_eval S e a).trans (all _ used _ row)

private theorem count_indicators (S : List Nat) (n : Nat) :
    (S.map fun v => if n == v then 1 else 0).sum = S.count n := by
  induction S with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,List.count_cons,ih]
    by_cases same : n = v
    · subst v
      simp only [beq_self_eq_true,ite_true]
      exact Nat.add_comm _ _
    · have l : ¬ (n == v) = true := fun h => same (beq_iff_eq.mp h)
      have r : ¬ (v == n) = true := fun h => same (beq_iff_eq.mp h).symm
      rw [ite_eq_right l,ite_eq_right r,Nat.zero_add,Nat.add_zero]

private theorem group_count (S : List Nat) (E : List Edge) (unique : S.Nodup)
    (cover : ∀ e ∈ E,endpoint S e ∈ S) :
    (S.map fun v => (E.filter fun e => endpoint S e == v).length).sum = E.length := by
  induction E with
  | nil => simp
  | cons e es ih =>
    have assigned := cover e List.mem_cons_self
    have earlier := ih (fun edge he => cover edge (List.mem_cons_of_mem _ he))
    have plus (v : Nat) : ((e :: es).filter fun x => endpoint S x == v).length =
        (if endpoint S e == v then 1 else 0) + (es.filter fun x => endpoint S x == v).length := by
      cases h : endpoint S e == v <;> simp [h,Nat.add_comm]
    simp only [plus,List.sum_map_add,count_indicators,unique.count_of_mem assigned,earlier,List.length_cons,Nat.add_comm]

theorem allocation_length (g : Graph) : (packetCNF (allocate g)).length = (input g).length := by
  have count := group_count (VertexCover.approxCover g) (edges g) (VertexCover.nodup_approxCover g)
    (fun _ he => endpoint_in he)
  have noEmpty (P : List Packet) : packetCNF (P.filter fun p => !p.2.isEmpty) = packetCNF P := by
    induction P with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨head,tails⟩
      cases tails <;> simp [packetCNF,rows] at ih ⊢ <;> rw [ih]
  rw [allocate,noEmpty]
  simpa only [input,rawPackets,packetCNF,packet,List.length_flatMap,List.map_map,Function.comp_def,
    rows,List.length_map] using count

theorem approximation (g : Graph) {k : Nat} (candidate : HasBudget (input g) k) :
    (allocate g).length ≤ 2 * k := by
  obtain ⟨S,declared,cover,small⟩ := (budget_iff_vertex_cover g k).mp candidate
  have bound := Cslib.Algorithms.Lean.VertexCover.length_matchingCover_le_two_mul_card
    (VertexCover.declaredEdges g) (c := S) (by
      intro u v hu
      have uv : u ∈ g.vertices ∧ v ∈ g.vertices := by
        rcases (SimpleGraph.fromRel_adj ..).mp hu with ⟨_,had|had⟩
        · exact (VertexCover.mem_declaredEdges.mp had).2
        · exact (VertexCover.mem_declaredEdges.mp had).2.symm
      exact cover u uv.1 v uv.2 ((VertexCover.fromRel_declaredEdges_adj uv.1 uv.2).mp hu))
  have trims : (allocate g).length ≤ (VertexCover.approxCover g).length := by
    simpa only [allocate,rawPackets,List.length_map] using List.length_filter_le (fun p : Packet => !p.2.isEmpty) (rawPackets g)
  exact trims.trans (bound.trans (Nat.mul_le_mul_left 2 small))

private def pathEdges : List Edge := [(0,1),(0,2),(1,3),(2,4)]

private def reorderedPath : List Edge := [(1,3),(0,1),(2,4),(0,2)]

theorem order_changes_greedy_savings :
    let first := pathEdges.map edgeRow
    let reordered := reorderedPath.map edgeRow
    (∀ c,c ∈ first ↔ c ∈ reordered) ∧
      SharedHead.pick first = some (anchored 0) ∧
      (SharedHead.remaining first (anchored 0)).length = 2 ∧
      SharedHead.pick (SharedHead.remaining first (anchored 0)) = none ∧
      SharedHead.pick reordered = some (anchored 1) ∧
      SharedHead.pick (SharedHead.remaining reordered (anchored 1)) = some (anchored 2) ∧
      SharedHead.remaining (SharedHead.remaining reordered (anchored 1)) (anchored 2) = [] := by
  intro first reordered
  refine ⟨?_,?_⟩
  · intro c
    simp [first,reordered,pathEdges,reorderedPath,or_comm,or_left_comm]
  · decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.HeadBudget
