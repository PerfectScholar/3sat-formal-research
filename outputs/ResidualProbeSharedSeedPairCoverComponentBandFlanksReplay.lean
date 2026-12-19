import ResidualProbeSharedSeedPairCoverComponentBandFlanksExamples

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Flanks

open TwinQuotient (WeightedQuery)

set_option maxHeartbeats 1800000

private def cycle : Edges := [(0,0),(2,2),(0,1),(1,2),(2,3),(3,4),(4,0)]
private def weights : Edges := [(0,1),(1,1),(2,1),(3,1),(4,1)]
private def query : WeightedQuery := ((cycle,weights),2)
private def bands : List Row := [(cycle,(0,5))]

private theorem catalog_read : catalog 1 query.1 = bands := by
  have parts : Components.split cycle = [cycle] := by decide +kernel
  have band : estimate 1 (cycle,weights) = (0,5) := by decide +kernel
  unfold catalog
  change (Components.split cycle).map _ = _
  rw [parts]
  simp [query,bands,band]

private theorem primary_silent : ComponentBands.portfolio 1 0 ((cycle,weights),2) = none := by
  decide +kernel

private theorem flank_no : ComponentBands.portfolio 1 0 ((cycle,weights),1) = some false := by
  decide +kernel

attribute [local irreducible] ComponentBands.portfolio

theorem first_round_really_stalls : Repeated.steps 1 0 query 1 = (some none,bands) := by
  change Repeated.scan 1 0 query (catalog 1 query.1) = _
  rw [catalog_read]
  apply Repeated.stalled_scan
  change 0 ≤ 2 ∧ 2 < 5 ∧
    ∀ row ∈ bands, row.2.1 < row.2.2 →
      ComponentBands.portfolio 1 0 ((row.1,weights),probeAt 2 row.2 (otherBounds (0,5) row)) = none
  refine ⟨by decide,by decide,fun row member _ => ?_⟩
  simp only [bands,List.mem_singleton] at member
  subst row
  exact primary_silent

private theorem flank_read :
    offers (ComponentBands.portfolio 1 0) query bands = [(none,(cycle,(2,5)))] := by
  have chosen : pick (ComponentBands.portfolio 1 0) (cycle,weights) 2 (0,5) = some (1,false) := by
    have locations : positions (0,5) = (1,3) := rfl
    have replied : tryAt (ComponentBands.portfolio 1 0) (cycle,weights) 2 1 = some (1,false) := by
      simp [tryAt,flank_no]
    simp [pick,locations,replied]
  change [inspect (ComponentBands.portfolio 1 0) weights 2 (0,5) (cycle,(0,5))] = _
  have rest : otherBounds (0,5) (cycle,(0,5)) = (0,0) := rfl
  have primary : probeAt 2 (0,5) (0,0) = 2 := rfl
  simp only [inspect,ite_eq_left (by decide : (0 : Nat) < 5),rest,primary,chosen]
  rfl

theorem flanks_refine_real_fixed_point :
    Repeated.run 1 0 query = (some none,bands) ∧
    offers (ComponentBands.portfolio 1 0) query (Repeated.run 1 0 query).2 =
      [(none,(cycle,(2,5)))] := by
  have closed : (Repeated.steps 1 0 query 1).1 = some none := by rw [first_round_really_stalls]
  have enough : 1 ≤ Repeated.fuel 1 query := by unfold Repeated.fuel; omega
  have frozen := Repeated.steps_stay closed (Repeated.fuel 1 query-1)
  rw [Nat.add_sub_of_le enough,first_round_really_stalls] at frozen
  have stopped : Repeated.run 1 0 query = (some none,bands) := frozen
  exact ⟨stopped,by simpa only [stopped] using flank_read⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Flanks
