import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickComponentCheck
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmGapPrecheck

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def denseKinkRamps : Ramps := [(10,1),(30,1)]

def denseKinkRows : GridRows := [(0,0,20),(1,0,21),(2,0,1),(3,0,2)]

theorem dense_kink_sample_exact : SampleFits denseKinkRamps (perturbedRows denseKinkRows) := by
  let bs := perturbedRows denseKinkRows
  have nd : (bs.map Prod.fst).Nodup := by decide
  have gate : zeroCoreGate denseKinkRamps bs=true := by decide
  have core : packedChainCheck denseKinkRamps 9 (coreBlock denseKinkRamps bs)=true := by decide
  have fit := packed_chain_sound (core_block_labels_nodup nd) core
  exact (zero_core_gate_exact nd).mpr ⟨gate,fit⟩

theorem dense_kink_component_controls :
    fineMomentCheck denseKinkRamps 1 denseKinkRows=none ∧
    hybridMomentCheck denseKinkRamps 1 9 denseKinkRows=none ∧
    thickMomentCheck denseKinkRamps 1 1 denseKinkRows=some true := by
  have old : fineMomentCheck denseKinkRamps 1 denseKinkRows=none := by decide
  have sparse : hybridMomentCheck denseKinkRamps 1 9 denseKinkRows=none := by decide
  let keys : List Int := [0]
  let tab := unitFiberRunRadius keys 1 (gridFiberVectors denseKinkRows)
  have prep : thickGridPrepare denseKinkRamps 1 keys denseKinkRows=some tab := by decide
  have ready : thickGeometryReady denseKinkRamps 1 keys denseKinkRows=true := by decide
  have passed : (thickComponentStates tab).all (thickComponentReady denseKinkRamps 1)=true := by decide
  obtain ⟨b,h⟩ := thick_moment_table_complete ready prep passed
  have score : cappedScoreRun 1 (gridFiberVectors denseKinkRows)=some [(0,some (-44,44))] := by decide
  have whole : thickMomentCheck denseKinkRamps 1 1 denseKinkRows=some b := by
    simpa [thickMomentCheck,score,keys] using h
  have out := (thick_moment_check_exact (by decide) whole).mpr dense_kink_sample_exact
  exact ⟨old,sparse,by simpa [out] using whole⟩

#print axioms dense_kink_sample_exact
#print axioms dense_kink_component_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

