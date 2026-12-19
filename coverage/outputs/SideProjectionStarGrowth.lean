import SideProjectionStar
import Scope407DoubleDecline

namespace CanonicalResidual.Coverage.SideProjectionStar

open Cslib.Logic.PL
open ProjectionWidth.ChoiceBipartite

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

private def center : Row := [0,1,2]
private def firstLeaf : Row := [3,4,5]
private def oldEdges : Edges := [(0,3),(0,4),(1,3),(1,4),(2,5)]
private def leaves (n : Nat) : Rows := firstLeaf :: (List.range n).map (fun i => [6+i])
private def menus (n : Nat) : Rows := center :: leaves n
private def edges (n : Nat) : Edges := oldEdges ++ (List.range n).map (fun i => (2,6+i))
private def arcs (n : Nat) : Arcs := rowGraph (menus n) (edges n)

private def newRows (n : Nat) : CNF Nat := (List.range n).map (fun i => [(6+i,true)])
private def newEdges (n : Nat) : CNF Nat := (List.range n).map (fun i => [(2,false),(6+i,false)])

/-- The exact earlier witness at n=0. Each step adds a fresh singleton leaf
and one denial from center position 2. -/
def extendWitness (n : Nat) : CNF Nat :=
  Scope407DoubleDecline.witness ++ newRows n ++ newEdges n

theorem extend_zero : extendWitness 0 = Scope407DoubleDecline.witness := rfl

private theorem read_rows (n : Nat) : choiceRows (extendWitness n) = menus n := by
  simp [extendWitness, newRows, newEdges, menus, leaves, center, firstLeaf,
    Scope407DoubleDecline.witness,Scope407DoubleDecline.base,Scope407DoubleDecline.rows,
    Scope407DoubleDecline.negative,choiceRows,List.filter_append,List.filter_map,Function.comp_def]

private theorem read_edges (n : Nat) : denials (extendWitness n) = edges n := by
  simp [extendWitness, newRows, newEdges, edges, oldEdges,
    Scope407DoubleDecline.witness,Scope407DoubleDecline.base,Scope407DoubleDecline.rows,
    Scope407DoubleDecline.negative,denials,denialRows,denial,
    List.filter_append,List.filter_map,Function.comp_def]

private theorem read_graph (n : Nat) :
    ConflictTransversal.decode (SideProjection.invert (extendWitness n)) = some (menus n,edges n) := by
  simp [ConflictTransversal.decode,ConflictTransversal.shapeCheck,ConflictTransversal.decodeRows,
    ConflictTransversal.negativeRow,ConflictTransversal.edgeRow,ConflictTransversal.endpoints,
    SideProjection.invert,extendWitness,newRows,newEdges,menus,leaves,center,firstLeaf,edges,oldEdges,
    Scope407DoubleDecline.witness,Scope407DoubleDecline.base,Scope407DoubleDecline.rows,
    Scope407DoubleDecline.negative,List.filter_append,List.filter_map,Function.comp_def]

private theorem raw_width (n : Nat) : NAE.SharedSelectors.widthCheck (extendWitness n) = true := by
  simp [NAE.SharedSelectors.widthCheck,extendWitness,newRows,newEdges,
    Scope407DoubleDecline.witness,Scope407DoubleDecline.base,Scope407DoubleDecline.rows,
    Scope407DoubleDecline.negative,Function.comp_def]

private theorem leaf_cases {n : Nat} {r : Row} (hr : r ∈ leaves n) :
    r = firstLeaf ∨ ∃ i, i < n ∧ r = [6+i] := by
  simpa [leaves,eq_comm (b := r)] using hr

private theorem edge_cases {n : Nat} {e : Edge} (he : e ∈ edges n) :
    e ∈ oldEdges ∨ ∃ i, i < n ∧ e = (2,6+i) := by
  simpa [edges,eq_comm (b := e)] using he

private theorem oriented (n : Nat) : SideProjection.Oriented (edges n,[center],leaves n) := by
  constructor
  · intro x xc tail
    have small : x ≤ 2 := by simp [center] at xc; omega
    obtain ⟨r,hr,rx⟩ := List.mem_flatten.mp tail
    rcases leaf_cases hr with rfl | ⟨i,_,rfl⟩
    · simp [firstLeaf] at rx
      omega
    · simp at rx
      omega
  · intro e he
    change e.1 ∈ ([center] : Rows).flatten ∧ e.2 ∈ (leaves n).flatten
    rcases edge_cases he with before | ⟨i,hi,rfl⟩
    · simp only [oldEdges,List.mem_cons,List.not_mem_nil,or_false] at before
      rcases before with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by decide +kernel,List.mem_flatten.mpr ⟨firstLeaf,List.mem_cons_self,by decide +kernel⟩⟩
    · refine ⟨by change 2 ∈ ([center] : Rows).flatten; decide +kernel,
        List.mem_flatten.mpr ⟨[6+i],?_,by simp⟩⟩
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr hi))
  · intro r hr
    rcases leaf_cases hr with rfl | ⟨i,_,rfl⟩
    · decide +kernel
    · simp

private theorem leaf_sinks {n : Nat} {r : Row} (hr : r ∈ leaves n) :
    SideProjection.starts ((edges n).map Prod.snd) r = false := by
  have sees (y : Nat) (ey : ∃ x, (x,y) ∈ edges n) (yr : y ∈ r) :
      SideProjection.starts ((edges n).map Prod.snd) r = false := by
    obtain ⟨x,ex⟩ := ey
    have hit : y ∈ (edges n).map Prod.snd := List.mem_map_of_mem ex
    apply Bool.eq_false_iff.mpr
    intro yes
    have no := List.all_eq_true.mp yes y yr
    simp only [List.contains_iff_mem.mpr hit, Bool.not_true, Bool.false_eq_true] at no
  rcases leaf_cases hr with rfl | ⟨i,hi,rfl⟩
  · exact sees 3 ⟨0,List.mem_append_left _ (by decide +kernel)⟩ (by decide +kernel)
  · exact sees (6+i) ⟨2,List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hi))⟩ (by simp)

private theorem owner_new {n i : Nat} (hi : i < n) : owner (menus n) (6+i) = i+2 := by
  let tail : Rows := (List.range n).map (fun j => [6+j])
  have ix : i < tail.length := by simpa [tail] using hi
  have idx : tail.findIdx (fun r => r.contains (6+i)) = i := by
    apply (List.findIdx_eq ix).mpr
    refine ⟨?_,?_⟩
    · simp [tail]
    · intro j hj
      simp only [tail,List.getElem_map,List.getElem_range,List.contains_cons,List.contains_nil,
        Bool.or_false,beq_eq_false_iff_ne]
      omega
  have first : center.contains (6+i) = false := by simp [center]; omega
  have second : firstLeaf.contains (6+i) = false := by simp [firstLeaf]; omega
  change (center::firstLeaf::tail).findIdx (fun r => r.contains (6+i)) = i+2
  simp only [List.findIdx_cons,first,second,Bool.false_eq_true,ite_false,idx]

private theorem arc_of_edge {n : Nat} {e : Edge} (he : e ∈ edges n) :
    rowArc (menus n) e = (0,1,true) ∨ ∃ i < n, rowArc (menus n) e = (0,i+2,true) := by
  rcases edge_cases he with before | ⟨i,hi,rfl⟩
  · apply Or.inl
    simp only [oldEdges,List.mem_cons,List.not_mem_nil,or_false] at before
    rcases before with rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact Or.inr ⟨i,hi,by
      change (0,owner (menus n) (6+i),true) = _
      rw [owner_new hi]⟩

private theorem all_spokes (n : Nat) :
    ∀ j, 0 < j → j < (menus n).length → (0,j,true) ∈ arcs n := by
  intro j pos inside
  have includeEdge (e : Edge) (he : e ∈ edges n) (same : rowArc (menus n) e = (0,j,true)) :
      (0,j,true) ∈ arcs n := by
    unfold arcs rowGraph
    apply List.mem_dedup.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨e,he,same⟩,?_⟩
    simp [onRows,inside,show 0 < (menus n).length by omega]
  by_cases one : j = 1
  · subst j
    exact includeEdge (0,3) (List.mem_append_left _ (by decide +kernel)) rfl
  · let i := j-2
    have bound : i < n := by simp [menus,leaves] at inside; dsimp [i]; omega
    have same : i+2 = j := by dsimp [i]; omega
    apply includeEdge (2,6+i) (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr bound)))
    change (0, owner (menus n) (6+i),true) = _
    rw [owner_new bound,same]

private theorem arcs_shape {n : Nat} {a : ParityReach.Edge} (ha : a ∈ arcs n) :
    a.1 = 0 ∧ 0 < a.2.1 ∧ a.2.2 = true := by
  have use := (List.mem_filter.mp (List.mem_dedup.mp ha)).1
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp use
  rcases arc_of_edge he with one | ⟨i,_,hi⟩
  · rw [one]; decide
  · rw [hi]; simp

theorem arbitrarily_many_leaves (n : Nat) :
    Star (extendWitness n) center (leaves n) (edges n) (arcs n) ∧ (leaves n).length = n+1 := by
  constructor
  · constructor
    · simp only [context,read_rows,read_edges,menus,arcs]
    · exact read_graph n
    · exact raw_width n
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | rest
      · decide +kernel
      · rcases leaf_cases rest with rfl | ⟨i,_,rfl⟩ <;> simp [firstLeaf]
    · exact oriented n
    · exact fun _ => leaf_sinks
    · exact fun _ => arcs_shape
    · exact all_spokes n
  · simp [leaves]

theorem grow_recognized (n : Nat) : recognizes (extendWitness n) = true :=
  (recognizes_exact _).mpr ⟨_,_,_,_,(arbitrarily_many_leaves n).1⟩

private def growModel (v : Nat) : Bool := (v == 0 || v == 5) || decide (6 ≤ v)

private theorem grow_sat (n : Nat) : (extendWitness n).Satisfiable := by
  refine ⟨growModel,?_⟩
  have old : Scope407DoubleDecline.witness.eval growModel = true := by decide +kernel
  have pos : (newRows n).eval growModel = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    have high : 6 ≤ 6+i := by omega
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,growModel,high]
  have neg : (newEdges n).eval growModel = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    have off : growModel 2 = false := by decide +kernel
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,off]
  simp only [extendWitness,CNF.eval_append,old,pos,neg,Bool.true_and]

theorem grow_decided (n : Nat) : SideProjection.solveCNF (extendWitness n) = some true := by
  obtain ⟨b,hit,correct⟩ := returns_of_check (grow_recognized n)
  exact hit.trans (congrArg some (correct.mpr (grow_sat n)))

theorem unbounded_family (n : Nat) :
    ∃ f c ls es a, Star f c ls es a ∧ ls.length = n+1 :=
  ⟨_,_,_,_,_,arbitrarily_many_leaves n⟩

end CanonicalResidual.Coverage.SideProjectionStar

#print axioms CanonicalResidual.Coverage.SideProjectionStar.unbounded_family
#print axioms CanonicalResidual.Coverage.SideProjectionStar.grow_decided

