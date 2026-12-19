import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairZeroDemandStarClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.ZeroDemand.StarClosure

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2100000
attribute [local irreducible] ComputableInPolyTime

def arm (ws : List Nat) (v : Nat) : Nat := ws.getD v 0

def dominantWeight (ws : List Nat) : Option Nat :=
  ws.find? fun w => decide (ws.sum ≤ 2*w)

private theorem arm_list (ws : List Nat) : (List.range ws.length).map (arm ws) = ws := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_map,List.getElem_range]
    exact List.getD_eq_getElem _ _ hi'

theorem arm_sum (ws : List Nat) : weightSum (Finset.range ws.length) (arm ws) = ws.sum := by
  unfold weightSum
  have h := (List.sum_toFinset (arm ws) (List.nodup_range (n := ws.length))).symm
  rw [List.toFinset_range,arm_list] at h
  exact h.symm

private theorem arm_mem {ws : List Nat} {i : Nat} (hi : i ∈ Finset.range ws.length) : arm ws i ∈ ws := by
  have hit : arm ws i ∈ (List.range ws.length).map (arm ws) :=
    List.mem_map_of_mem (List.mem_range.mpr (Finset.mem_range.mp hi))
  rwa [arm_list] at hit

private theorem mem_arm {ws : List Nat} {w : Nat} (hw : w ∈ ws) :
    ∃ i ∈ Finset.range ws.length, arm ws i = w := by
  rw [← arm_list ws] at hw
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp hw
  exact ⟨i,Finset.mem_range.mpr (List.mem_range.mp hi),eq⟩

theorem dominant_weight_exact (ws : List Nat) :
    (dominantWeight ws).isSome = true ↔ ∃ i ∈ Finset.range ws.length, weightSum (Finset.range ws.length) (arm ws) ≤ 2*arm ws i := by
  rw [arm_sum]
  constructor
  · intro picked
    cases h : dominantWeight ws with
    | none => simp [h] at picked
    | some w =>
      have member : w ∈ ws := List.mem_of_find?_eq_some h
      have ok := of_decide_eq_true (List.find?_some (p := fun w => decide (ws.sum ≤ 2*w)) h)
      obtain ⟨i,hi,eq⟩ := mem_arm member
      exact ⟨i,hi,by rwa [eq]⟩
  · rintro ⟨i,hi,ok⟩
    cases h : dominantWeight ws with
    | some w => rfl
    | none =>
      have missing := List.find?_eq_none.mp h (arm ws i) (arm_mem hi)
      simp [ok] at missing

theorem dominant_weight_representation (ws : List Nat) (many : 4 ≤ ws.length)
    (positive : ∀ w ∈ ws, 0 < w) {scale : Nat} (scalePos : 0 < scale) :
    (dominantWeight ws).isSome = true ↔ ∃ e, Exact (Finset.range ws.length) (arm ws) scale e := by
  rw [dominant_weight_exact]
  exact (large_star_pairwise_iff (by simpa using many) (fun i hi => positive _ (arm_mem hi)) scalePos).symm

theorem dominant_weight_poly : ComputableInPolyTime dominantWeight (encList encNat) (encOption encNat) := by
  let D := encList encNat
  let a := binary_sum.comp (fst D encNat)
  let b := binary_mul' (const 2) (snd D encNat)
  exact findWithInput (test := fun (ws : List Nat) w => decide (ws.sum ≤ 2*w)) id' (binary_le' a b)

theorem dominant_weight_controls :
    dominantWeight [1,1,1,1] = none ∧
    dominantWeight [1,1,1,3] = some 3 ∧
    dominantWeight [1,1,1,2] = none := by decide

#print axioms dominant_weight_representation
#print axioms dominant_weight_poly
#print axioms dominant_weight_controls

end ZeroDemand.StarClosure
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
