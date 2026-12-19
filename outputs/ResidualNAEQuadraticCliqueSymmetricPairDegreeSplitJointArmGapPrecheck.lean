import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroGapWindowNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmIntegratedJointNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmGapRadiusBound

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
attribute [local irreducible] ComputableInPolyTime

def gapPrecheckedSample (rs : Ramps) (bs : Charges) : Option Bool :=
  if gapWindowGate rs (coreBlock rs bs) then integratedSampleCheck rs bs else some false

theorem gap_prechecked_sample_exact {rs : Ramps} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : gapPrecheckedSample rs bs=some o) :
    o=true↔SampleFits rs bs := by
  by_cases passed : gapWindowGate rs (coreBlock rs bs)=true
  · exact integrated_sample_check_exact unique (by simpa [gapPrecheckedSample,passed] using hit)
  · have eq : false=o := by simpa [gapPrecheckedSample,passed] using hit
    rw [← eq]
    constructor
    · intro h
      contradiction
    · intro fit
      have core := ((zero_core_gate_exact unique).mp fit).2
      exact False.elim (passed (gap_window_gate_necessary core (core_block_labels_nodup unique)))

theorem gap_prechecked_sample_preserves {rs : Ramps} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (hit : integratedSampleCheck rs bs=some true) :
    gapPrecheckedSample rs bs=some true := by
  have fit := (integrated_sample_check_exact unique hit).mp rfl
  have core := ((zero_core_gate_exact unique).mp fit).2
  have pass := gap_window_gate_necessary core (core_block_labels_nodup unique)
  simp [gapPrecheckedSample,pass,hit]

theorem gap_prechecked_sample_poly :
    ComputableInPolyTime (fun p : Ramps×Charges=>gapPrecheckedSample p.1 p.2)
      (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encIntBin))) (encOption encBool) := by
  let rs := fst (encList (encPair encNat encNat)) (encList (encPair encNat encIntBin))
  let check := gap_window_gate_poly.comp (rs.prod core_block_poly)
  exact check.ite integrated_sample_check_poly (const (some false))

theorem gap_precheck_control :
    zeroCoreGate [(10,1)] [(0,20),(1,21),(2,29),(3,30)]=true ∧
      gapPrecheckedSample [(10,1)] [(0,20),(1,21),(2,29),(3,30)]=some false := by decide

#print axioms gap_prechecked_sample_exact
#print axioms gap_prechecked_sample_preserves
#print axioms gap_prechecked_sample_poly
#print axioms gap_precheck_control

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
