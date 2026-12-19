import ResidualAffineBoundarySyndromeGuardPathBypassPairsNative
import ResidualAffineBoundarySyndromeGuardPathBypassPairsFamily
import ResidualAffineBoundarySyndromeGuardPathFactorsRawLadder

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.BypassPairs.Raw

open Cslib.Logic.PL
open Factors.RawLadder (moveName relabelWire)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire valid decoded parse exterior)

set_option maxHeartbeats 870000
set_option maxRecDepth 4200

def rail (n i : Nat) : Nat := 3*n+1+i

def bypassRows (n i : Nat) : CNF Nat :=
  [[moveName n (layerLabel 0 false),(rail n i,true)],
   [moveName n (layerLabel 0 true),(rail n i,false)]]

def input (n : Nat) (indices : List Nat) : CNF Nat :=
  indices.flatMap (bypassRows n) ++ Factors.RawLadder.input n

def arms (n : Nat) (indices : List Nat) : List (Nat × Literal Nat × Literal Nat) :=
  indices.map fun i => (2*n+i,layerLabel 0 false,layerLabel 0 true)

private theorem old_names (n : Nat) :
    names (Factors.RawLadder.input n) = Factors.leadNames (Factors.RawLadder.input n) := by
  simp [names,Factors.leadNames,Factors.RawLadder.input,front,Factors.leadGuard,
    Factors.RawLadder.stageRow,List.flatMap_assoc]

theorem names_iff {n : Nat} (positive : 0 < n) (indices : List Nat) (j : Nat) :
    j ∈ names (input n indices) ↔ j ∈ Factors.leadNames (Factors.RawLadder.input n) := by
  have old : j ∈ ((Factors.RawLadder.input n).flatMap front) ↔
      j ∈ Factors.leadNames (Factors.RawLadder.input n) := by
    rw [← old_names]
    exact List.mem_dedup.symm
  simp only [names,input,List.flatMap_append,List.mem_dedup,List.mem_append,old]
  refine ⟨fun h => h.elim ?_ id,Or.inr⟩
  intro new
  obtain ⟨i,_,used⟩ := List.mem_flatMap.mp (show j ∈ indices.flatMap (fun i => (bypassRows n i).flatMap front) from by
    simpa only [List.flatMap_assoc] using new)
  have sides : j = (moveName n (layerLabel 0 false)).1 ∨ j = (moveName n (layerLabel 0 true)).1 := by
    simpa [bypassRows,front] using used
  rcases sides with rfl | rfl
  · exact Factors.RawLadder.lead_mem.mpr ⟨0,positive,false,rfl⟩
  · exact Factors.RawLadder.lead_mem.mpr ⟨0,positive,true,rfl⟩

private theorem guard_in {n : Nat} (positive : 0 < n) (indices : List Nat) (b : Bool) :
    (names (input n indices)).contains (moveName n (layerLabel 0 b)).1 = true :=
  List.contains_iff_mem.mpr ((names_iff positive indices _).mpr
    (Factors.RawLadder.lead_mem.mpr ⟨0,positive,b,rfl⟩))

private theorem rail_out {n : Nat} (positive : 0 < n) (indices : List Nat) (i : Nat) :
    (names (input n indices)).contains (rail n i) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨j,hj,b,e⟩ := Factors.RawLadder.lead_mem.mp
    ((names_iff positive indices _).mp (List.contains_iff_mem.mp yes))
  cases b <;> simp only [rail,moveName,layerLabel,Bool.toNat_true,Bool.toNat_false] at e <;> omega

private theorem old_parse {n : Nat} (positive : 0 < n) (indices : List Nat) (r : Clause Nat) :
    parse (names (input n indices)) r = parse (Factors.leadNames (Factors.RawLadder.input n)) r := by
  have h (l : Literal Nat) (_ : l ∈ r) :
      (names (input n indices)).contains l.1 = (Factors.leadNames (Factors.RawLadder.input n)).contains l.1 := by
    apply Bool.eq_iff_iff.mpr
    simpa only [List.contains_iff_mem] using names_iff positive indices l.1
  unfold parse exterior CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.interior
  rw [List.filter_congr h,List.filter_congr (fun l hl => congrArg Bool.not (h l hl))]

private theorem front_parse {n : Nat} (positive : 0 < n) (indices : List Nat) (i : Nat) :
    parse (names (input n indices)) [moveName n (layerLabel 0 false),(rail n i,true)] =
      some (some (moveName n (layerLabel 0 false)),(0,n+3+(2*n+i))) := by
  have ends : rail n i + 2 = n+3+(2*n+i) := by unfold rail; omega
  simp only [parse,exterior,CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.interior,List.filter_cons,List.filter_nil,
    guard_in positive indices false,rail_out positive indices i,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,ite_true,ite_false]
  rw [← ends]
  rfl

private theorem back_parse {n : Nat} (positive : 0 < n) (indices : List Nat) (i : Nat) :
    parse (names (input n indices)) [moveName n (layerLabel 0 true),(rail n i,false)] =
      some (some (moveName n (layerLabel 0 true)),(n+3+(2*n+i),1)) := by
  have ends : rail n i + 2 = n+3+(2*n+i) := by unfold rail; omega
  simp only [parse,exterior,CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.interior,List.filter_cons,List.filter_nil,
    guard_in positive indices true,rail_out positive indices i,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,ite_true,ite_false]
  rw [← ends]
  rfl

theorem input_valid {n : Nat} (positive : 0 < n) (indices : List Nat) :
    valid (names (input n indices)) (input n indices) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  rcases List.mem_append.mp hr with new | old
  · obtain ⟨i,_,inArm⟩ := List.mem_flatMap.mp new
    rcases List.mem_cons.mp inArm with rfl | back
    · simp [front_parse positive indices i]
    · obtain rfl := List.mem_singleton.mp back
      simp [back_parse positive indices i]
  · rw [old_parse positive indices r]
    exact List.all_eq_true.mp (Factors.RawLadder.input_valid n) r old

theorem decoded_parallel {n : Nat} (positive : 0 < n) (indices : List Nat) :
    decoded (names (input n indices)) (input n indices) =
      (parallel n (arms n indices)).map (relabelWire (moveName n)) := by
  have tail : decoded (names (input n indices)) (Factors.RawLadder.input n) =
      decoded (Factors.leadNames (Factors.RawLadder.input n)) (Factors.RawLadder.input n) := by
    unfold decoded
    exact List.flatMap_congr fun r _ => by rw [old_parse positive indices r]
  have head : decoded (names (input n indices)) (indices.flatMap (bypassRows n)) =
      (armWires n (arms n indices)).map (relabelWire (moveName n)) := by
    simp only [decoded,armWires,arms,List.flatMap_assoc,List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr
    intro i _
    simp [bypassRows,front_parse positive indices i,back_parse positive indices i,relabelWire]
  calc
    _ = decoded (names (input n indices)) (indices.flatMap (bypassRows n)) ++
         decoded (names (input n indices)) (Factors.RawLadder.input n) := by
      change ((indices.flatMap (bypassRows n) ++ Factors.RawLadder.input n).flatMap
        (fun r => (parse (names (input n indices)) r).toList)) = _
      exact List.flatMap_append
    _ = _ := by rw [head,tail,Factors.RawLadder.input_decoded]; simp [parallel]

theorem strip_relabel (name : Literal Nat → Literal Nat) (ws : List Wire) :
    (strip (ws.map (relabelWire name))).2 = ((strip ws).2).map (relabelWire name) := by
  have vertex : Factors.vertices (ws.map (relabelWire name)) = Factors.vertices ws := by
    simp [Factors.vertices,List.flatMap_map,relabelWire]
  have sameCheck (v : Nat) : removable (ws.map (relabelWire name)) v = removable ws v := by
    simp only [removable,List.all_map]
    rfl
  have same : pivots (ws.map (relabelWire name)) = pivots ws := by
    unfold pivots
    rw [vertex]
    exact List.filter_congr (fun v _ => sameCheck v)
  simp only [strip,same,retained,List.filter_map]
  rfl

theorem input_solve_before_fallback {n : Nat} (positive : 0 < n) (indices : List Nat) (width fallback : Nat) :
    ∃ b, attempt width 2 ([],input n indices) = some b ∧ solveCNF width 2 fallback (input n indices) = some b := by
  have scope : visible [] (names (input n indices)) = names (input n indices) := by
    change names (input n indices) ++ [] = _
    exact List.append_nil _
  have hit : (solveAt 2 ([],input n indices) (names (input n indices))).isSome = true := by
    simp only [solveAt,scope,input_valid positive,ite_true,decoded_parallel positive]
    apply solveGraph_total (show AffineWidthTwo.replace [] = some (AffineWidthTwo.consequences []) from rfl)
    rw [strip_relabel,strip_parallel positive]
    exact Factors.RawLadder.factor_relabel _ (Factors.ladder_factor_total n)
  have recognized := attempt_discovers (q := ([],input n indices)) (width := width) List.mem_cons_self hit
  cases h : attempt width 2 ([],input n indices) with
  | none => simp [h] at recognized
  | some b => exact ⟨b,rfl,by simp only [solveCNF,h,Option.orElse_some]⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.BypassPairs.Raw
