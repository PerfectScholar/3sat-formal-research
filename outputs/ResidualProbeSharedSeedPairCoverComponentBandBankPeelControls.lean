import ResidualProbeSharedSeedPairCoverComponentBandBankPeelNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition

theorem single_neighborhood_misses_high_bank {m x : Nat} {g : Edges} (large : 1 < m)
    (live : x ∈ vertices (graph m g)) :
    ∃ y ∈ highBank m, y ∉ Pivot.neighbors (graph m g) x := by
  obtain ⟨choices,_,many,usable⟩ := (reservoir (cap := 0) (by omega : 0+1 < m)).room x live
  have nonempty : choices ≠ [] := by intro empty; simp [empty] at many
  obtain ⟨y,found⟩ := List.exists_mem_of_ne_nil choices nonempty
  obtain ⟨inBank,nonEdge⟩ := usable y found
  exact ⟨y,inBank,fun used => (ComplementJoin.mem_complement.mp nonEdge).2.2.2
    (Pivot.neighbors_iff.mp used)⟩

theorem structural_comparison (cap width : Nat) (q : FixedPadding.Query) :
    let m := scale cap width
    let h := (hardQuery cap width q).1.1
    Combined.portfolio cap width (hardQuery cap width q) = none ∧
      (∀ x ∈ vertices h, ∃ y ∈ highBank m, y ∉ Pivot.neighbors h x) ∧
      tryPair h 0 m = some (FixedPadding.shifted (paddingWidth m) q.1,bankSize m) ∧
      (discover h).isSome := by
  dsimp only
  have large : 1 < scale cap width := by unfold scale; omega
  exact ⟨(hard_stalls cap width q).2,fun _ live => single_neighborhood_misses_high_bank large live,
    checked_peel (by omega) (Nat.le_refl _) (by omega),discovers_hard (by omega) _⟩

theorem triangle_declines : discover [(0,1),(1,2),(2,0)] = none := by decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition
