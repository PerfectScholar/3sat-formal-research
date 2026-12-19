import ReplayResidueLayout1743

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueLayout.Selection.Replay

open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Gadget)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks
open Bucket.Sweep.Replay (coreCase)

set_option maxHeartbeats 5600000
set_option maxRecDepth 25000

private theorem flatMap_bound {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (bound : ∀ a ∈ xs,(f a).length ≤ k) : (xs.flatMap f).length ≤ k*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := bound x (by simp)
    have rest := ih (fun y hy => bound y (by simp [hy]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem compile_size_bound (n : Nat) (rows : System) :
    (compile n rows).length ≤ 2*rows.length + (pivots n rows).length*(pivots n rows).length := by
  let cs := pivots n rows
  have cover : ∀ r ∈ rows,(coverClauses (choices cs r)).length ≤ 2 := by
    intro r _
    match choices cs r with
    | [] | [_] | [_,_] | _ :: _ :: _ :: _ => simp [coverClauses]
  have pair (j k : Nat) : (pairClauses rows j k).length ≤ 1 := by
    cases c : compatible rows j k <;> simp [pairClauses,c]
  have alone (j : Nat) : (cs.flatMap (pairClauses rows j)).length ≤ cs.length := by
    simpa using flatMap_bound cs (pairClauses rows j) 1 (fun k _ => pair j k)
  unfold compile
  rw [List.length_append]
  exact Nat.add_le_add (flatMap_bound rows _ 2 cover)
    (flatMap_bound cs _ cs.length (fun j _ => alone j))

theorem cycle_selection :
    ∃ js,select 4 ResidueLayout.Replay.cycle = some js ∧ Valid 4 ResidueLayout.Replay.cycle js := by
  obtain ⟨names,old,cover,safe⟩ := ResidueLayout.Replay.an_alternative_selection_exists
  have subset : [0,2] ⊆ pivots 4 ResidueLayout.Replay.cycle := by simp [names]
  have avail := (select_available 4 ResidueLayout.Replay.cycle).mpr ⟨[0,2],subset,cover,safe⟩
  obtain ⟨js,eq⟩ := Option.isSome_iff_exists.mp avail
  exact ⟨js,eq,select_sound eq⟩

def joined : System :=
  (ResidueLayout.Replay.shared.map fun r => ⟨r.coeffs ++ [0,0,0,0],r.rhs⟩) ++
    (ResidueLayout.Replay.cycle.map fun r => ⟨List.replicate 8 0 ++ r.coeffs,r.rhs⟩)

theorem joined_old_scan_misses : ResidueLayout.scan 12 joined = none := by
  decide +kernel

theorem joined_selected_sat : solve 12 joined = some true := by
  decide +kernel

theorem joined_dense_entry_sat : Prime.finishWithSelection 12 joined = some true := by
  have size : Width 12 joined := by simp [Width,joined,ResidueLayout.Replay.shared,ResidueLayout.Replay.cycle]
  have keep : Peel.trim 12 joined = joined := by decide +kernel
  cases old : Prime.finishWithLayout 12 joined with
  | none => simp [Prime.finishWithSelection,old,keep,joined_selected_sat]
  | some b =>
    have accepted := (solve_exact size joined_selected_sat).mp rfl
    have isTrue := (Prime.finish_with_layout_exact size old).mpr accepted
    simp [Prime.finishWithSelection,old,isTrue]

def threeCandidates : System :=
  [⟨[1,1,1,0,0,0],0⟩,⟨[1,0,0,1,0,0],0⟩,
    ⟨[0,1,0,0,1,0],0⟩,⟨[0,0,1,0,0,1],0⟩]

theorem candidate_triple_has_no_layout :
    pivots 6 threeCandidates = [0,1,2] ∧ ¬ ∃ js,Valid 6 threeCandidates js := by
  have cs : pivots 6 threeCandidates = [0,1,2] := by decide +kernel
  refine ⟨cs,?_⟩
  rintro ⟨js,g⟩
  let r : Row := ⟨[1,1,1,0,0,0],0⟩
  have hr : r ∈ threeCandidates := by simp [r,threeCandidates]
  exact ((show ¬ (choices (pivots 6 threeCandidates) r).length ≤ 2 by decide +kernel)
    (row_at_most_two g hr))

theorem candidate_triple_can_be_satisfiable : Peel.Accepts 6 threeCandidates := by
  refine ⟨fun _ => false,fun r hr => ?_⟩
  simp only [threeCandidates,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide +kernel

theorem overlap_no_selection : select 9 ResidueLayout.Replay.overlapping = none := by
  decide +kernel

theorem raw_prior_decision_retained (g : Gadget) (k cap : Nat) :
    Packet.Horn.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack coreCase))) = some true :=
  Packet.Horn.decide_retains (Bucket.Relative.Replay.raw_core_solved g k cap)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueLayout.Selection.Replay
