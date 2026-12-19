import ResidualHornSharedProductFactoredTransversalTriangle

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle

open Cslib.Logic.PL Cslib.Complexity
open SharedJoinHardness (Frames)
open Fans (Adj Fan conflictEdges)

set_option maxRecDepth 19000
set_option maxHeartbeats 4400000

theorem thin (f : CNF Nat) : Thin (encode f).1 := by
  intro c hc
  obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp hc
  simp [edge]

theorem shared_support (f : CNF Nat) (v : Nat) :
    v ∈ (encode f).1.vars ↔ v ∈ XORSAT.labels (encode f).2 := by
  change v ∈ (edgeRows (graph f)).vars ↔ v ∈ XORSAT.labels (board f)
  rw [board_labels]
  constructor
  · intro used
    obtain ⟨c,hc,b,lit⟩ := CNF.mem_vars.mp used
    obtain ⟨⟨u,w⟩,edgeUsed,rfl⟩ := List.mem_map.mp hc
    obtain ⟨_,left,right⟩ := graph_shaped f (u,w) edgeUsed
    simp [edge] at lit
    omega
  · intro scope
    let i := v/3
    have within : i < f.length+1 := by dsimp [i]; omega
    have view : v = slot i 0 ∨ v = slot i 1 ∨ v = slot i 2 := by dsimp [slot,i]; omega
    have included (u w : Nat) (h : (u,w) ∈ triangle i) : edge u w ∈ edgeRows (graph f) :=
      List.mem_map_of_mem (List.mem_append_left _ (local_mem.mpr ⟨i,within,h⟩))
    have pair01 := included (slot i 0) (slot i 1) (by simp [triangle])
    have pair02 := included (slot i 0) (slot i 2) (by simp [triangle])
    rcases view with h | h | h
    · exact CNF.mem_vars.mpr ⟨_,pair01,false,by simp [edge,h]⟩
    · exact CNF.mem_vars.mpr ⟨_,pair01,false,by simp [edge,h]⟩
    · exact CNF.mem_vars.mpr ⟨_,pair02,false,by simp [edge,h]⟩

theorem one_falsifies {f : CNF Nat} {c : Clause Nat} (used : c ∈ (encode f).1) :
    c.eval (fun _ => true) = false := by
  obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp used
  rfl

theorem frontier_fixed (f : CNF Nat) : Frontier.step (encode f) = encode f :=
  frontier_fixed_on_board f _ (thin f) (shared_support f) (fun _ => one_falsifies)

private theorem local_same {f : CNF Nat} {x y : Nat} (used : (x,y) ∈ localEdges f) :
    x/3 = y/3 := by
  obtain ⟨i,_,inGroup⟩ := local_mem.mp used
  obtain ⟨j,hj,k,hk,_,rfl,rfl⟩ := triangle_mem inGroup
  rw [Fans.slot_block i hj,Fans.slot_block i hk]

private theorem conflict_scope {f : CNF Nat} {x y : Nat} (used : (x,y) ∈ conflictEdges (marks f)) :
    3 ≤ x ∧ 3 ≤ y := by
  obtain ⟨l,hl,come⟩ := List.mem_flatMap.mp used
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp come
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨mark_lower hl,mark_lower (List.mem_filter.mp hr).1⟩

theorem external_edges {f : CNF Nat} {x y : Nat} (used : Adj (graph f) x y)
    (apart : x/3 ≠ y/3) : Adj (conflictEdges (marks f)) x y := by
  rcases used with h | h
  · exact .inl ((List.mem_append.mp h).resolve_left (fun hit => apart (local_same hit)))
  · exact .inr ((List.mem_append.mp h).resolve_left (fun hit => apart (local_same hit).symm))

theorem no_fan {f : CNF Nat} (shape : f.IsExactThreeDistinct) (x : Nat) :
    ¬ Fan f (graph f) x := by
  rintro ⟨i,hi,other,all⟩
  have real (j : Nat) (hj : j < 3) : Adj (conflictEdges (marks f)) x (slot i j) :=
    external_edges (all j hj) (by rw [Fans.slot_block i hj]; exact other.symm)
  have transports (j : Nat) (hj : j < 3) : Adj (Fans.packed f) x (slot i j) :=
    (real j hj).elim (fun h => .inl (List.mem_append_right _ h)) (fun h => .inr (List.mem_append_right _ h))
  have pin := Fans.only_anchor_fan shape ⟨i,hi,other,transports⟩
  have min := (real 0 (by decide)).elim (fun h => (conflict_scope h).1) (fun h => (conflict_scope h).2)
  omega

theorem grouped_stopped {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    AffineCoverGrouped.Saturation.Stopped (source (encode f)) := by
  rw [source_eq]
  exact (Fans.grouped_stopped_iff (graph_shaped f)).mpr (no_fan shape)

theorem grouped_close_fixed {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    AffineCoverGrouped.Saturation.close (source (encode f)) = source (encode f) := by
  let q := source (encode f)
  have stopped : AffineCoverGrouped.Saturation.Stopped q := grouped_stopped shape
  have ordinary : AffineCoverGrouped.Saturation.ordinary q = false :=
    (AffineCoverGrouped.Saturation.ordinary_off q).mpr stopped.1
  have step : AffineCoverGrouped.Saturation.step q = q := by
    simp [AffineCoverGrouped.Saturation.step,ordinary,stopped.2]
  exact Function.iterate_fixed step q.2.length

theorem grouped_query_nonempty (f : CNF Nat) : (source (encode f)).2 ≠ [] := by
  have inGraph : (slot 0 0,slot 0 1) ∈ graph f :=
    List.mem_append_left _ (local_mem.mpr ⟨0,by omega,by simp [triangle]⟩)
  have hit : AffineClauseVolume.deny (edge (slot 0 0) (slot 0 1)) ∈ (source (encode f)).2 := by
    rw [source_eq]
    exact List.mem_map_of_mem inGraph
  intro eq
  rw [eq] at hit
  exact List.not_mem_nil hit

theorem fan_solver_declines {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    Fans.solve (f,graph f) = none := by
  let p : Fans.Input := (f,graph f)
  let q := Fans.query f (graph f)
  have same : source (encode f) = q := source_eq f
  have stopped : AffineCoverGrouped.Saturation.Stopped q := by
    rw [← same]
    exact grouped_stopped shape
  have empty : Fans.centres p = [] :=
    (Fans.centres_empty_iff (p := p) (graph_shaped f)).mpr stopped.2
  have compiled : Fans.compile p = q := by
    have keepAll : Fans.keep [] = fun _ => true := rfl
    simp [Fans.compile,empty,keepAll,q,p,Fans.query]
  have step : AffineCoverPairClosure.step q = q := by
    simp [AffineCoverPairClosure.step,stopped.1.1,stopped.1.2]
  have closed : AffineCoverPairClosure.close q = q := Function.iterate_fixed step q.2.length
  have residual : q.2 ≠ [] := by rw [← same]; exact grouped_query_nonempty f
  change Fans.solve p = none
  rw [Fans.solve,compiled,AffineCoverPairClosure.run,closed]
  simp [AffineCoverPairClosure.finish,List.isEmpty_iff.not.mpr residual]

def Fixed (p : Frames) : Prop :=
  Frontier.step p = p ∧ AliasQuotient.Separated p.2 ∧
  AffineCoverGrouped.Saturation.close (source p) = source p

theorem encode_fixed {f : CNF Nat} (shape : f.IsExactThreeDistinct) : Fixed (encode f) :=
  ⟨frontier_fixed f,separated f,grouped_close_fixed shape⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle
