import ResidualProbeSharedSeedPairCoverSignedInteractionBitTime
import ResidualProbeSharedSeedPairCoverSignedInteractionControls

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

open TwoPortPrices (atMask Prices)

private def wide (a : Nat) : List Term :=
  [((0,1),(0,a,a,0)),((0,0),(a,0,0,0)),((1,1),(0,0,0,a))]

private theorem wide_merge (a : Nat) : merge (wide a) = wide a := by
  simp [merge,wide,oriented,gather,byKey,sumTables,Prices.empty,Prices.left,Prices.right,Prices.both]

private theorem wide_frame (a : Nat) : Compatible (merge (wide a)) (fun _ => false) := by
  rw [wide_merge]
  intro r used
  simp only [wide,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · right
    simp [conditioned,retable,atMask,Submodular,diagonal,offDiagonal,Prices.empty,Prices.left,Prices.right,Prices.both]
  · exact .inl rfl
  · exact .inl rfl

theorem wide_threshold_exact (a k : Nat) :
    solve (wide a,k) = some (decide (a ≤ k)) := by
  have enough : within (wide a) k ↔ a ≤ k := by
    constructor
    · rintro ⟨assign,fit⟩
      have min : a ≤ score (wide a) assign := by
        cases x : assign 0 <;> cases y : assign 1 <;>
          simp [score,wide,atMask,x,y,Prices.empty,Prices.left,Prices.right,Prices.both]
      exact min.trans fit
    · intro budget
      exact ⟨fun _ => false,by simpa [score,wide,atMask,Prices.empty,Prices.left,Prices.right,Prices.both] using budget⟩
  cases h : solve (wide a,k) with
  | none => exact False.elim ((solve_missing _).mp h ⟨_,wide_frame a⟩)
  | some b =>
    have yes := (solve_exact h).trans enough
    congr 1
    exact Bool.eq_iff_iff.mpr (yes.trans decide_eq_true_iff.symm)

theorem binary_capacity_gap (bits : Nat) :
    solve (wide (2^bits),2^bits-1) = some false ∧ solve (wide (2^bits),2^bits) = some true := by
  have positive : 0 < (2:Nat)^bits := by positivity
  simp only [wide_threshold_exact]
  exact ⟨congrArg some (decide_eq_false (by omega)),congrArg some (decide_eq_true le_rfl)⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
