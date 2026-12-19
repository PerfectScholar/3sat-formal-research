import ResidualAffineBoundarySyndromeGuardPathBypassPairsRun
import ResidualAffineBoundarySyndromeGuardPathFactorsLadder

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.BypassPairs

open Cslib.Logic.PL
open AffineRows (Equations)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire)

set_option maxHeartbeats 780000

def armWires (n : Nat) (arms : List (Nat × Literal Nat × Literal Nat)) : List Wire :=
  arms.flatMap fun (i,l,r) => [(some l,(0,n+3+i)),(some r,(n+3+i,1))]

def parallel (n : Nat) (arms : List (Nat × Literal Nat × Literal Nat)) : List Wire :=
  armWires n arms ++ ladder n

private theorem arm_shape {n : Nat} {arms : List (Nat × Literal Nat × Literal Nat)}
    {w : Wire} (seen : w ∈ armWires n arms) :
    ∃ v, n+2 < v ∧ (w.2 = (0,v) ∨ w.2 = (v,1)) := by
  obtain ⟨⟨i,l,r⟩,_,h⟩ := List.mem_flatMap.mp seen
  refine ⟨n+3+i,by omega,?_⟩
  rcases List.mem_cons.mp h with rfl | last
  · exact Or.inl rfl
  · obtain rfl := List.mem_singleton.mp last
    exact Or.inr rfl

private theorem ladder_bound {n : Nat} {w : Wire} (seen : w ∈ ladder n) :
    w.2.1 ≤ n+2 ∧ w.2.2 ≤ n+2 := by
  rcases Factors.ladder_wire_cases seen with rfl | rfl | ⟨i,hi,b,rfl⟩
  · simp
  · simp
  · simp [layerWire]; omega

private theorem arm_pivot {n : Nat} {arms : List (Nat × Literal Nat × Literal Nat)}
    {v : Nat} (member : v ∈ Factors.vertices (parallel n arms)) (high : n+2 < v) :
    v ∈ pivots (parallel n arms) := by
  apply List.mem_filter.mpr
  refine ⟨member,removable_exact.mpr ⟨by omega,by omega,?_⟩⟩
  intro w hw touched
  rcases List.mem_append.mp hw with extra | old
  · obtain ⟨p,_,front | back⟩ := arm_shape extra
    · rw [front] at touched
      change 0 = v ∨ p = v at touched
      have same : p = v := touched.resolve_left (by omega)
      exact Or.inl (by rw [front,same])
    · rw [back] at touched
      change p = v ∨ 1 = v at touched
      have same : p = v := touched.resolve_right (by omega)
      exact Or.inr (by rw [back,same])
  · have bound := ladder_bound old
    rcases touched with h | h <;> omega

private theorem ladder_stage {n i : Nat} (hi : i < n) :
    layerWire i false ∈ ladder n :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr hi,List.mem_cons_self⟩))

private theorem no_old_pivot {n v : Nat} {arms : List (Nat × Literal Nat × Literal Nat)}
    (positive : 0 < n) (bound : v ≤ n+2) :
    v ∉ pivots (parallel n arms) := by
  intro hit
  obtain ⟨noStart,noEnd,edges⟩ := pivots_spec hit
  have middle : 2 ≤ v := by omega
  have falseAt {i : Nat} (hi : i < n) (adj : i+2 = v ∨ i+3 = v) : False := by
    have h := edges (layerWire i false) (List.mem_append_right _ (ladder_stage hi)) adj
    rcases h with impossible | impossible
    · have same := congrArg Prod.fst impossible
      change i+2 = 0 at same
      omega
    · have same := congrArg Prod.snd impossible
      change i+3 = 1 at same
      omega
  by_cases last : v = n+2
  · exact falseAt (i := n-1) (by omega) (Or.inr (by omega))
  · exact falseAt (i := v-2) (by omega) (Or.inl (by omega))

theorem strip_parallel {n : Nat} (positive : 0 < n) (arms : List (Nat × Literal Nat × Literal Nat)) :
    (strip (parallel n arms)).2 = ladder n := by
  let ps := pivots (parallel n arms)
  let keep (w : Wire) := !ps.contains w.2.1 && !ps.contains w.2.2
  change ((armWires n arms ++ ladder n).filter keep) = ladder n
  have killed : (armWires n arms).filter keep = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w seen
    obtain ⟨use,ready⟩ := List.mem_filter.mp seen
    obtain ⟨v,hv,front | back⟩ := arm_shape use
    · have last := (Factors.vertices_wire (List.mem_append_left (ladder n) use)).2
      rw [front] at last
      have excluded : v ∈ ps := arm_pivot last hv
      simp [keep,front] at ready
      exact ready.2 excluded
    · have first := (Factors.vertices_wire (List.mem_append_left (ladder n) use)).1
      rw [back] at first
      have excluded : v ∈ ps := arm_pivot first hv
      simp [keep,back] at ready
      exact ready.1 excluded
  have kept : (ladder n).filter keep = ladder n := by
    apply List.filter_eq_self.mpr
    intro w used
    obtain ⟨slow,fast⟩ := ladder_bound used
    have left : w.2.1 ∉ ps := no_old_pivot positive slow
    have right : w.2.2 ∉ ps := no_old_pivot positive fast
    simp [keep,left,right]
  rw [List.filter_append,killed,kept,List.nil_append]

theorem parallel_total {n : Nat} (positive : 0 < n) {F G : Equations}
    (frame : AffineWidthTwo.replace F = some G) (arms : List (Nat × Literal Nat × Literal Nat)) :
    (solveGraph 2 F (parallel n arms)).isSome = true :=
  solveGraph_total frame (by rw [strip_parallel positive arms]; exact Factors.ladder_factor_total n)

theorem parallel_empty_frame_total {n : Nat} (positive : 0 < n) (arms : List (Nat × Literal Nat × Literal Nat)) :
    (solveGraph 2 [] (parallel n arms)).isSome = true :=
  parallel_total positive (show AffineWidthTwo.replace [] = some (AffineWidthTwo.consequences []) from rfl) arms

end CanonicalResidual.PhaseJoin.GuardPathProjection.BypassPairs
