import ResidualColourPortPhaseJoin
import ResidualColourPortPhaseJoinBipartite
import ResidualColourPortPhaseForceControls

namespace CanonicalResidual.ColourApexFold.PortPhaseJoin.Controls

open EdgeCutFactor.Controls (discord)
open PortPhaseForce.Controls (ports)
open TwoPortProjection.Discovery (frame)
open TilePartialScan (parts)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

def body (i : Nat) : List Nat := (List.range 8).map fun v => 2+8*i+v

def armEdges (i : Nat) : List Edge :=
  let k := 2+8*i
  [(0,k+6),(1,k+7),(k,k+6),(k+1,k+7)] ++
    (List.range 3).flatMap fun u => (List.range 3).map fun v => (k+u,k+3+v)

def joined : Graph :=
  (List.range 26,(List.range 3).flatMap armEdges)

def shade (x : Nat) : Fin 2 :=
  if 2 ≤ x ∧ 3 ≤ (x-2)%8 then 1 else 0

theorem joined_bipartite : Colourable joined 2 := by
  have endpoints : joined.2.all (fun e => shade e.1 != shade e.2) = true := by decide +kernel
  refine ⟨shade,fun a _ b _ h => ?_⟩
  rcases adjacent_iff.mp h with forward | back
  · exact bne_iff_ne.mp (List.all_eq_true.mp endpoints (a,b) forward)
  · exact (bne_iff_ne.mp (List.all_eq_true.mp endpoints (b,a) back)).symm

theorem joined_no_learning : PortPhaseForce.run joined = PairQuotient.normalize joined :=
  Bipartite.previous_run_normalize joined_bipartite

abbrev q : PortPhaseForce.Cut := (PairQuotient.normalize joined,ports)
private abbrev cleared := frame q

private def seed (i : Fin 3) : Nat := 2+8*i.val

private def pathOffsets (j : Fin 8) : List Nat :=
  [[],[3,1],[3,2],[3],[4],[5],[6],[3,1,7]][j.val]'(by simp)

private def route (h : Graph) (x : Nat) (rest : List Nat) (target : Nat) : Bool :=
  match rest with
  | [] => x == target
  | y::ys => adjacent h x y && route h y ys target

private theorem route_exact {h : Graph} {x target : Nat} {rs : List Nat}
    (hit : route h x rs target = true) :
    CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.Walk h.2 x target := by
  induction rs generalizing x with
  | nil =>
    have eq : x = target := beq_iff_eq.mp hit
    subst target
    exact .refl
  | cons y more ih =>
    obtain ⟨edge,remaining⟩ := Bool.and_eq_true_iff.mp hit
    have link : Merge.Arc h.2 x y := adjacent_iff.mp edge
    exact (Relation.ReflTransGen.single link).trans (ih remaining)

private theorem cleared_shape :
    cleared = (List.range' 2 24, (List.range 3).flatMap fun i =>
      let k := 2+8*i
      [(k,k+3),(k,k+4),(k,k+5),(k,k+6),(k+1,k+3),(k+1,k+4),(k+1,k+5),(k+1,k+7),
      (k+2,k+3),(k+2,k+4),(k+2,k+5)]) := by decide +kernel

private theorem checked_routes (i : Fin 3) (j : Fin 8) :
    route cleared (seed i) ((pathOffsets j).map (seed i + ·)) (seed i+j.val) = true := by
  rw [cleared_shape]
  have h : ∀ i : Fin 3,∀ j : Fin 8,
      route (List.range' 2 24,(List.range 3).flatMap fun k =>
        let r := 2+8*k
        [(r,r+3),(r,r+4),(r,r+5),(r,r+6),(r+1,r+3),(r+1,r+4),(r+1,r+5),(r+1,r+7),
        (r+2,r+3),(r+2,r+4),(r+2,r+5)]) (seed i)
        ((pathOffsets j).map (seed i + ·)) (seed i+j.val) = true := by decide +kernel
  exact h i j

private theorem body_view {i : Fin 3} {v : Nat} (used : v ∈ body i.val) :
    ∃ j : Fin 8,v = seed i+j.val := by
  obtain ⟨j,bound,eq⟩ := List.mem_map.mp used
  exact ⟨⟨j,List.mem_range.mp bound⟩,eq.symm⟩

private theorem body_closed (i : Fin 3) :
    TwoPortProjection.Enclosed q.1 q.2 (body i.val) := by
  apply (TwoPortProjection.closedCheck_exact (q.1,q.2,body i.val)).mp
  fin_cases i <;> decide +kernel

private theorem body_filter (i : Fin 3) :
    cleared.1.filter (body i.val).contains = body i.val := by
  rw [cleared_shape]
  fin_cases i <;> decide +kernel

private theorem canonical_component (i : Fin 3) :
    TwoPortProjection.Discovery.component (cleared,seed i) = body i.val := by
  let inside := body i.val
  have first : seed i ∈ inside := List.mem_map.mpr ⟨0,by decide,by simp [seed]⟩
  change TerminalCut.Ports.flood cleared.2 cleared.1 (seed i) = body i.val
  rw [← body_filter i]
  apply List.filter_congr
  intro v live
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    have reach := TerminalCut.Ports.flood_exact.mpr ⟨live,(Merge.connected_exact cleared.2 (seed i) v).mp yes⟩
    exact List.contains_iff_mem.mpr (TwoPortProjection.Discovery.component_in_enclosure
      (q := q) (body_closed i) first reach)
  · intro yes
    obtain ⟨j,rfl⟩ := body_view (List.contains_iff_mem.mp yes)
    exact (Merge.connected_exact cleared.2 (seed i) _).mpr (route_exact (checked_routes i j))

private theorem component_from_inside {v : Nat} (i : Fin 3) (used : v ∈ body i.val) :
    TwoPortProjection.Discovery.component (cleared,v) = body i.val := by
  obtain ⟨j,rfl⟩ := body_view used
  exact (TerminalCut.Ports.flood_same (route_exact (checked_routes i j))).symm.trans (canonical_component i)

theorem joined_parts :
    parts (frame (PairQuotient.normalize joined,ports)) = [body 0,body 1,body 2] := by
  change (cleared.1.map (fun v => TwoPortProjection.Discovery.component (cleared,v))).dedup = _
  have replace (v : Nat) (live : v ∈ cleared.1) :
      TwoPortProjection.Discovery.component (cleared,v) = body ((v-2)/8) := by
    rw [cleared_shape,List.mem_range'] at live
    have hi : (v-2)/8 < 3 := by omega
    refine component_from_inside ⟨(v-2)/8,hi⟩ (List.mem_map.mpr ⟨(v-2)%8,?_,?_⟩)
    · exact List.mem_range.mpr (Nat.mod_lt _ (by decide))
    · change 2+8*((v-2)/8)+(v-2)%8 = v
      omega
  rw [List.map_congr_left replace,cleared_shape]
  decide +kernel

private def trialArm (i : Nat) : Graph :=
  let k := 2+8*i
  (0 :: body i,[(0,k+6),(0,k+7),(k,k+3),(k,k+4),(k,k+5),(k,k+6),
    (k+1,k+3),(k+1,k+4),(k+1,k+5),(k+1,k+7),(k+2,k+3),(k+2,k+4),(k+2,k+5)])

private theorem arm_query (i : Fin 3) :
    PortPhaseForce.materialize ((TwoPortProjection.interior q.1 q.2 (body i.val),q.2),true) =
      trialArm i.val := by
  fin_cases i <;> decide +kernel

theorem arm_zero_yes : query (q,body 0) true = some true := by
  change localSolve (PortPhaseForce.materialize ((TwoPortProjection.interior q.1 q.2 (body (0 : Fin 3).val),q.2),true)) = _
  rw [arm_query 0]
  decide +kernel

theorem arm_one_yes : query (q,body 1) true = some true := by
  change localSolve (PortPhaseForce.materialize ((TwoPortProjection.interior q.1 q.2 (body (1 : Fin 3).val),q.2),true)) = _
  rw [arm_query 1]
  decide +kernel

theorem arm_two_yes : query (q,body 2) true = some true := by
  change localSolve (PortPhaseForce.materialize ((TwoPortProjection.interior q.1 q.2 (body (2 : Fin 3).val),q.2),true)) = _
  rw [arm_query 2]
  decide +kernel


theorem joined_accepts_same :
    slot (inspect (PairQuotient.normalize joined,ports)) true = some true := by
  have gate : guard (PairQuotient.normalize joined,ports) true = true := by decide +kernel
  change slot (collect ((PairQuotient.normalize joined,ports),parts (frame (PairQuotient.normalize joined,ports)))) true = _
  rw [collect_at,joined_parts]
  simp [gate,arm_zero_yes,arm_one_yes,arm_two_yes,CanonicalResidual.ProjectionWidth.HullSplit.meet]


end CanonicalResidual.ColourApexFold.PortPhaseJoin.Controls