import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawFixture
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationSourceAlias
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankTablesObserveCongruence

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 650000
attribute [local irreducible] ProjectedPins.viable observe observeSite gather finish collect layout

private def addedGate : Mixed := ([⟨[3,4,10],false⟩],[[(10,false)]])
private def oldGate : Mixed := ([⟨[3,4],false⟩],[])

private theorem bridge_pieces (released : Bool) :
    piece (padded released) [3,4,10] = addedGate ∧
      piece (SourceControl.source released) [3,4] = oldGate := by
  cases released <;> decide +kernel

private theorem other_pieces (released : Bool) :
    piece (padded released) SourceControl.gateSite =
      piece (SourceControl.source released) SourceControl.gateSite ∧
    piece (padded released) [0,1,2] = piece (SourceControl.source released) [0,1,2] := by
  cases released <;> decide +kernel

theorem padded_bridge_extension (a : Nat → Bool) :
    Extends addedGate [3,4] a ↔ Extends oldGate [3,4] a := by
  constructor
  · rintro ⟨w,affine,pinned,agrees⟩
    have zero : w 10 = false := by
      change CNF.eval w ([[(10,false)]] : CNF Nat) = true at pinned
      simpa [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] using pinned
    refine ⟨w,?_,rfl,agrees⟩
    intro e he
    change e ∈ ([⟨[3,4],false⟩] : XORSAT.System) at he
    obtain rfl := List.mem_singleton.mp he
    have included : (⟨[3,4,10],false⟩ : AffineEquation Nat) ∈ addedGate.1 := List.mem_cons_self
    simpa [AffineEquation.Holds,zero,Bool.add_eq_xor] using affine _ included
  · rintro ⟨w,affine,_,agrees⟩
    let extended (v : Nat) := if v = 10 then false else w v
    refine ⟨extended,?_,rfl,?_⟩
    · intro e he
      change e ∈ ([⟨[3,4,10],false⟩] : XORSAT.System) at he
      obtain rfl := List.mem_singleton.mp he
      have included : (⟨[3,4],false⟩ : AffineEquation Nat) ∈ oldGate.1 := List.mem_cons_self
      simpa [AffineEquation.Holds,extended,Bool.add_eq_xor] using affine _ included
    · intro v used
      have apart : v ≠ 10 := by
        intro h
        subst v
        exact (by decide : 10 ∉ ([3,4] : Names)) used
      simpa [extended,apart] using agrees v used

private theorem exterior_thin : ProjectedPins.Binary SourceControl.exterior := by
  have check : SourceControl.exterior.all (fun r => Decidable.decide (r.length ≤ 2)) = true := by
    decide +kernel
  exact fun _ used => of_decide_eq_true (List.all_eq_true.mp check _ used)

theorem padded_bridge_report :
    observe 2 8 SourceControl.exterior addedGate [3,4] =
      observe 2 8 SourceControl.exterior oldGate [3,4] := by
  have addedShort : ProjectedPins.Binary addedGate.2 := by
    intro row used
    change row ∈ ([[(10,false)]] : CNF Nat) at used
    obtain rfl := List.mem_singleton.mp used
    decide
  have oldShort : ProjectedPins.Binary oldGate.2 := by
    intro row used
    exact (List.not_mem_nil used).elim
  obtain ⟨r₁,left⟩ := observe_complete (k := 2) (cap := 8) (w := 2) (ports := [3,4])
    exterior_thin addedShort (by decide) (by decide) (by decide)
  obtain ⟨r₂,right⟩ := observe_complete (k := 2) (cap := 8) (w := 2) (ports := [3,4])
    exterior_thin oldShort (by decide) (by decide) (by decide)
  rw [left,right,observe_congr exterior_thin addedShort oldShort left right
    (fun a _ => padded_bridge_extension a)]

private theorem raw_gather_eq (released : Bool) :
    gather 2 8 (padded released) (layout (padded released)) =
      gather 2 8 (SourceControl.source released) (layout (SourceControl.source released)) := by
  obtain ⟨newBridge,originalBridge⟩ := bridge_pieces released
  obtain ⟨gate,choice⟩ := other_pieces released
  rw [padded_layout,SourceControl.source_layout,gather,gather]
  simp only [List.map_cons,List.map_nil,observeSite]
  have high : boundary SourceControl.exterior.distinctVars [3,4,10] = [3,4] := by decide +kernel
  have low : boundary SourceControl.exterior.distinctVars [3,4] = [3,4] := by decide +kernel
  have gateShape : ([6,7,8,5,9] : Names) = SourceControl.gateSite := rfl
  rw [high,low,newBridge,originalBridge,padded_bridge_report,gateShape,gate,choice]

private theorem gates_live (released : Bool) :
    XORSAT.solve (padded released).1 = true ∧ XORSAT.solve (SourceControl.source released).1 = true := by
  let a := ([0] : Names).contains
  have h₁ : (padded released).1.all (fun e => Decidable.decide (e.Holds a)) = true := by
    cases released <;> decide +kernel
  have h₂ : (SourceControl.source released).1.all (fun e => Decidable.decide (e.Holds a)) = true := by
    cases released <;> decide +kernel
  exact ⟨(XORSAT.solve_eq_true_iff _).mpr ⟨a,fun e h => of_decide_eq_true (List.all_eq_true.mp h₁ e h)⟩,
    (XORSAT.solve_eq_true_iff _).mpr ⟨a,fun e h => of_decide_eq_true (List.all_eq_true.mp h₂ e h)⟩⟩

theorem raw_collect_eq (released : Bool) :
    collect 2 8 (decode (formula released)) = collect 2 8 (SourceControl.source released) := by
  have narrow₁ : (padded released).2.all AffineBinaryAbsorption.binary = true := by
    cases released <;> decide +kernel
  have narrow₂ : (SourceControl.source released).2.all AffineBinaryAbsorption.binary = true := by
    cases released <;> decide +kernel
  obtain ⟨live₁,live₂⟩ := gates_live released
  have exterior₁ := congrArg Prod.snd (padded_layout released)
  have exterior₂ := congrArg Prod.snd (SourceControl.source_layout released)
  rw [decodes_padded,collect,collect,ite_eq_left narrow₁,ite_eq_left narrow₂,
    ite_eq_left live₁,ite_eq_left live₂]
  change finish (layout (padded released)).2 (gather 2 8 (padded released) (layout (padded released))) =
    finish (layout (SourceControl.source released)).2
      (gather 2 8 (SourceControl.source released) (layout (SourceControl.source released)))
  rw [raw_gather_eq,exterior₁,exterior₂]

theorem raw_alias_found {released : Bool} {b : Batch}
    (found : collect 2 8 (decode (formula released)) = some b) :
    Alias.find b = some SourceControl.gateLink := by
  rw [raw_collect_eq] at found
  exact SourceControl.source_alias_found found

theorem raw_gate_unit {b : Batch} (found : collect 2 8 (decode (formula false)) = some b) :
    ∃ r ∈ b.2, SourceControl.gateLiteral ∈ reportForced (merge b SourceControl.gateLink).1
      (transform b.1 SourceControl.gateLink r) := by
  rw [raw_collect_eq] at found
  exact SourceControl.source_bridge_learns found

theorem raw_gate_survivor {b : Batch} (found : collect 2 8 (decode (formula true)) = some b) :
    ∃ r ∈ b.2, SourceControl.gateLiteral ∉ reportForced (merge b SourceControl.gateLink).1
      (transform b.1 SourceControl.gateLink r) := by
  rw [raw_collect_eq] at found
  exact SourceControl.source_bridge_counterphase found

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw
