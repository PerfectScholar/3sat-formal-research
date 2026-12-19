import ResidualAffineBoundarySyndromeGuardPathBypassRegionsRun
import ResidualAffineBoundarySyndromeGuardPathBypassPairsFamily

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.BypassRegions

open Cslib.Logic.PL
open Cofactor (Assignment)
open AffineRows (Equations)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire Respects reachable_reads)

set_option maxHeartbeats 850000

def Separated (n : Nat) (extra : List Wire) : Prop :=
  ∀ w ∈ extra, (w.2.1 = 0 ∨ n+2 < w.2.1) ∧ (w.2.2 = 1 ∨ n+2 < w.2.2) ∧
    (n+2 < w.2.1 ∨ n+2 < w.2.2) ∧ (internal w = true → w.1 = none)

private theorem old_bounds {n : Nat} {w : Wire} (seen : w ∈ ladder n) :
    w.2.1 ≤ n+2 ∧ w.2.2 ≤ n+2 := by
  rcases Factors.ladder_wire_cases seen with rfl | rfl | ⟨i,hi,b,rfl⟩
  · simp
  · simp
  · simp [layerWire]; omega

private theorem extra_high {n : Nat} {extra : List Wire} {w : Wire} (split : Separated n extra)
    (listed : w ∈ extra) (inside : internal w = true) : n+2 < w.2.1 ∧ n+2 < w.2.2 := by
  obtain ⟨fst,snd⟩ := Bool.and_eq_true_iff.mp inside
  obtain ⟨start,finish,_,_⟩ := split w listed
  exact ⟨start.resolve_left ((inner_exact _).mp fst).1,finish.resolve_left ((inner_exact _).mp snd).2⟩

private theorem marked_low {n : Nat} {extra : List Wire} (split : Separated n extra)
    {v : Nat} (tagged : v ∈ marked (extra ++ ladder n)) : v ≤ n+2 := by
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp tagged
  obtain ⟨inside,guarded⟩ := List.mem_filter.mp h
  obtain ⟨listed,inner⟩ := List.mem_filter.mp inside
  rcases List.mem_append.mp listed with new | old
  · rw [(split w new).2.2.2 inner] at guarded
    contradiction
  · exact (old_bounds old).1

private theorem weak_high {n : Nat} {extra : List Wire} (split : Separated n extra) :
    Respects (weak (extra ++ ladder n)) (fun p => decide (n+2 < p)) := by
  intro e h once
  obtain ⟨w,whereUsed,line⟩ := List.mem_flatMap.mp h
  obtain ⟨used,inside⟩ := List.mem_filter.mp whereUsed
  have sameSide : (n+2 < w.2.1 ↔ n+2 < w.2.2) := by
    rcases List.mem_append.mp used with new | old
    · obtain ⟨left,right⟩ := extra_high split new inside
      exact ⟨fun _ => right,fun _ => left⟩
    · obtain ⟨left,right⟩ := old_bounds old
      omega
  rcases List.mem_cons.mp line with rfl | swapped
  · exact decide_eq_true (sameSide.mp (of_decide_eq_true once))
  · obtain rfl := List.mem_singleton.mp swapped
    exact decide_eq_true (sameSide.mpr (of_decide_eq_true once))

private theorem high_port {n : Nat} {extra : List Wire} (split : Separated n extra)
    {v : Nat} (present : v ∈ Factors.vertices (extra ++ ladder n)) (high : n+2 < v) :
    v ∈ ports (extra ++ ladder n) := by
  refine ports_spec.mpr ⟨present,(inner_exact _).mpr ⟨by omega,by omega⟩,?_⟩
  intro s hs path
  have yes : decide (n+2 < s) = true := reachable_reads (weak_high split) path (decide_eq_true high)
  exact (Nat.not_lt_of_ge (marked_low split hs)) (of_decide_eq_true yes)

private theorem stage_wire {n i : Nat} (bound : i < n) : layerWire i false ∈ ladder n :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr bound,List.mem_cons_self⟩))

private theorem stage_marked {n i : Nat} (bound : i < n) (extra : List Wire) :
    i+2 ∈ marked (extra ++ ladder n) := by
  have joined : internal (layerWire i false) = true := by simp [internal,layerWire,inner]
  exact List.mem_map_of_mem (List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨List.mem_append_right _ (stage_wire bound),joined⟩,rfl⟩)

private theorem no_old_port {n v : Nat} (positive : 0 < n) (bound : v ≤ n+2) (extra : List Wire) :
    v ∉ ports (extra ++ ladder n) := by
  intro h
  obtain ⟨_,mid,pure⟩ := ports_spec.mp h
  obtain ⟨notStart,notEnd⟩ := (inner_exact _).mp mid
  have atLeast : 2 ≤ v := by omega
  by_cases atLast : v = n+2
  · let i := n-1
    have hi : i < n := by omega
    have joined : internal (layerWire i false) = true := by simp [internal,layerWire,inner]
    have both := weak_has_both (List.mem_append_right extra (stage_wire hi)) joined
    have eq : v = i+3 := by dsimp [i]; omega
    have back : (v,i+2) ∈ weak (extra ++ ladder n) := by
      rw [eq]; exact both.2
    exact pure (i+2) (stage_marked hi extra) (.single back)
  · let i := v-2
    have hi : i < n := by omega
    have eq : v = i+2 := by dsimp [i]; omega
    have tag : v ∈ marked (extra ++ ladder n) := eq.symm ▸ stage_marked hi extra
    exact pure v tag .refl

theorem strip_separated {n : Nat} (positive : 0 < n) {extra : List Wire} (split : Separated n extra) :
    (strip (extra ++ ladder n)).2 = ladder n := by
  let ps := ports (extra ++ ladder n)
  let keep (w : Wire) := !ps.contains w.2.1 && !ps.contains w.2.2
  change (extra ++ ladder n).filter keep = ladder n
  have removed : extra.filter keep = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w mem
    obtain ⟨used,kept⟩ := List.mem_filter.mp mem
    obtain ⟨inNames,outNames⟩ := Factors.vertices_wire (List.mem_append_left (ladder n) used)
    have neither : w.2.1 ∉ ps ∧ w.2.2 ∉ ps := by simpa [keep] using kept
    exact (split w used).2.2.1.elim (fun h => neither.1 (high_port split inNames h))
      (fun h => neither.2 (high_port split outNames h))
  have retained : (ladder n).filter keep = ladder n := by
    apply List.filter_eq_self.mpr
    intro w used
    obtain ⟨lo,hi⟩ := old_bounds used
    have notFrom : w.2.1 ∉ ps := no_old_port positive lo extra
    have notTo : w.2.2 ∉ ps := no_old_port positive hi extra
    simp [keep,notFrom,notTo]
  rw [List.filter_append,removed,retained,List.nil_append]

def links (n : Nat) (pairs : List (Nat × Nat)) : List Wire :=
  pairs.map fun p => (none,(n+3+p.1,n+3+p.2))

theorem linked_extension (n : Nat) (arms : List (Nat × Literal Nat × Literal Nat)) (pairs : List (Nat × Nat)) :
    Separated n (links n pairs ++ BypassPairs.armWires n arms) := by
  have high (i : Nat) : n+2 < n+3+i := by omega
  intro w hw
  rcases List.mem_append.mp hw with near | arm
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp near
    exact ⟨Or.inr (high p.1),Or.inr (high p.2),Or.inl (high p.1),fun _ => rfl⟩
  · obtain ⟨⟨i,l,r⟩,_,used⟩ := List.mem_flatMap.mp arm
    rcases List.mem_cons.mp used with rfl | rest
    · refine ⟨Or.inl rfl,Or.inr (high i),Or.inr (high i),?_⟩
      simp [internal,inner]
    · obtain rfl := List.mem_singleton.mp rest
      refine ⟨Or.inr (high i),Or.inl rfl,Or.inl (high i),?_⟩
      simp [internal,inner]

theorem solve_linked_family {n : Nat} (positive : 0 < n) (arms : List (Nat × Literal Nat × Literal Nat))
    (pairs : List (Nat × Nat)) {F G : Equations} (frame : AffineWidthTwo.replace F = some G) :
    (solveGraph 2 F ((links n pairs ++ BypassPairs.armWires n arms) ++ ladder n)).isSome = true :=
  solveGraph_total frame (by rw [strip_separated positive (linked_extension n arms pairs)]; exact Factors.ladder_factor_total n)

end CanonicalResidual.PhaseJoin.GuardPathProjection.BypassRegions
