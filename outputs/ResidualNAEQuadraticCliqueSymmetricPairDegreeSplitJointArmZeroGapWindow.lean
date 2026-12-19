import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroGapMatching

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def zeroGapPairs (rs : Ramps) (ps : List GapPair) : List GapPair :=
  ps.filter fun p=>signedProfile rs (pairGap p:Int)==0

def gapMatchingValid (bs : Charges) (ps : List GapPair) : Bool :=
  decide (((matchingRows ps).map Prod.fst).Nodup) &&
    (matchingRows ps).all (fun d=>bs.contains d)

def gapMatchingGate (rs : Ramps) (bs : Charges) (ps : List GapPair) : Bool :=
  let active := zeroGapPairs rs ps
  if gapMatchingValid bs active then signedProfile rs (matchingGapRadius active:Int)==0
  else true

theorem gap_matching_gate_necessary {rs : Ramps} {bs : Charges} (fit : SampleFits rs bs)
    (unique : (bs.map Prod.fst).Nodup) (ps : List GapPair) :
    gapMatchingGate rs bs ps=true := by
  let active := zeroGapPairs rs ps
  by_cases valid : gapMatchingValid bs active=true
  · have hs := valid
    simp only [gapMatchingValid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at hs
    have each : ∀ p∈active,signedProfile rs (pairGap p:Int)=0 := by
      intro p mem
      exact beq_iff_eq.mp (List.mem_filter.mp mem).2
    have zero := matching_zero_gap_radius fit unique active hs.1 hs.2 each
    simp [gapMatchingGate,active,valid,zero]
  · simp [gapMatchingGate,active,valid]

def gapWindow (bs : Charges) (a width : Nat) : Charges :=
  bs.filter fun d=>decide (a≤d.2.natAbs ∧ d.2.natAbs≤a+width)

def mirrorGapMatching (bs : Charges) : List GapPair :=
  let ordered := bs.insertionSort (fun x y : Nat×Int=>x.2.natAbs≤y.2.natAbs)
  (ordered.zip ordered.reverse).filter fun p=>decide (p.1.1<p.2.1)

def gapWindowGate (rs : Ramps) (bs : Charges) : Bool :=
  rs.all fun r=>bs.all fun d=>
    gapMatchingGate rs bs (mirrorGapMatching (gapWindow bs d.2.natAbs r.1))

theorem gap_window_gate_necessary {rs : Ramps} {bs : Charges} (fit : SampleFits rs bs)
    (unique : (bs.map Prod.fst).Nodup) : gapWindowGate rs bs=true := by
  unfold gapWindowGate
  apply List.all_eq_true.mpr
  intro r _
  apply List.all_eq_true.mpr
  intro d _
  exact gap_matching_gate_necessary fit unique _

theorem gap_window_controls :
    gapWindowGate [(10,1)] [(0,20),(1,21),(2,29),(3,30)]=false ∧
    gapWindowGate [(10,1)] [(0,-20),(1,21),(2,-22),(3,23)]=true := by decide

theorem gap_window_core_rejection :
    ¬SampleFits [(10,1)] [(0,20),(1,21),(2,29),(3,30)] := by
  intro fit
  have passed := gap_window_gate_necessary fit (by decide)
  rw [gap_window_controls.1] at passed
  contradiction

#print axioms gap_matching_gate_necessary
#print axioms gap_window_gate_necessary
#print axioms gap_window_controls
#print axioms gap_window_core_rejection

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
