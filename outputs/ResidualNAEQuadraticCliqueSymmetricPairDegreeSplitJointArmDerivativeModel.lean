import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDerivativePackedNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective

set_option maxHeartbeats 3500000

def generalCap (rs : Ramps) (bs : Charges) : Nat := 4*(rs.length+1)*(bs.length+1)

def generalJointModel (m : Model) (bs : Charges) (cs : Members) : Model :=
  let cleared := clearModel m (groupNames cs)
  let patch := sampledPatch (groupRamps m cs) bs
  (cleared.1++patch.1,cleared.2++patch.2)

theorem primitive_base_labels_nodup (m : Model) (u : Nat) :
    ((primitiveBase m u).map Prod.fst).Nodup := by
  have eq : (primitiveBase m u).map Prod.fst=activeNeighbors m u := by
    simp [primitiveBase,coefficientRows,List.map_map,Function.comp_def]
  rw [eq]
  exact (List.nodup_dedup _).filter _

theorem general_joint_energy {m : Model} {bs : Charges} {cs : Members}
    (fit : SampleFits (groupRamps m cs) bs) (s : Nat → Int) (valid : Ternary s) :
    energy (generalJointModel m bs cs) s=
      energy (clearModel m (groupNames cs)) s+profile (groupRamps m cs) (fieldRows bs s).natAbs := by
  have patch := fit s valid
  simp only [generalJointModel,energy,List.map_append,List.sum_append,signedProfile] at patch ⊢
  linarith only [patch]

theorem general_joint_feasible {m : Model} {bs : Charges} {cs : Members}
    (valid : GroupValid m bs cs) (fit : SampleFits (groupRamps m cs) bs) (threshold : Int) :
    (∃ s : Nat → Int, Ternary s ∧ energy m s < threshold) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy (generalJointModel m bs cs) s < jointThreshold m cs threshold := by
  constructor
  · rintro ⟨s,hs,paid⟩
    refine ⟨s,hs,?_⟩
    have orig := group_decomposition valid s
    have lower := group_cost_lower m bs cs s hs
    rw [normalized_ramps_exact] at lower
    rw [general_joint_energy fit s hs,jointThreshold]
    unfold groupRamps
    omega
  · rintro ⟨s,hs,paid⟩
    let t := optimizeGroup m bs s cs
    have ht := optimize_ternary m bs s cs hs
    have orig := group_decomposition valid t
    rw [show groupCost m bs cs t = _ from optimize_attains valid s,
      show energy (clearModel m (groupNames cs)) t = _ from optimize_clear m bs cs s,
      normalized_ramps_exact] at orig
    rw [general_joint_energy fit s hs,jointThreshold] at paid
    unfold groupRamps at paid
    exact ⟨t,ht,by omega⟩

def generalJointCandidate (m : Model) (bs : Charges) : Bool :=
  let cs := groupMembers m bs
  let rs := groupRamps m cs
  decide (2 ≤ cs.length) && packedChainCheck rs (generalCap rs bs) bs

def tryGeneralJoint (p : ThresholdModel × Nat) : Option ThresholdModel :=
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  if generalJointCandidate m bs then some (generalJointModel m bs cs,jointThreshold m cs p.1.2) else none

theorem try_general_joint_exact {p : ThresholdModel × Nat} {out : ThresholdModel} (hit : tryGeneralJoint p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1.1 s < p.1.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  have passed : generalJointCandidate m bs=true := by
    cases h : generalJointCandidate m bs
    · change (if generalJointCandidate m bs then _ else none)=some out at hit
      simp [h] at hit
    · rfl
  have e : (generalJointModel m bs cs,jointThreshold m cs p.1.2)=out := by
    change (if generalJointCandidate m bs then _ else none)=some out at hit
    simpa [passed] using hit
  have check : packedChainCheck (groupRamps m cs) (generalCap (groupRamps m cs) bs) bs=true := by
    simp only [generalJointCandidate,Bool.and_eq_true] at passed
    exact passed.2
  rw [← e]
  exact general_joint_feasible (members_valid m bs (primitive_names m p.2))
    (packed_chain_sound (primitive_base_labels_nodup m p.2) check) p.1.2

def findGeneralRoot (p : ThresholdModel) : Option Nat :=
  (modelNames p.1).find? (fun u => generalJointCandidate p.1 (primitiveBase p.1 u))

def autoGeneralJoint (p : ThresholdModel) : Option ThresholdModel :=
  (findGeneralRoot p).bind fun u => tryGeneralJoint (p,u)

theorem auto_general_joint_exact {p out : ThresholdModel} (hit : autoGeneralJoint p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1 s < p.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  cases h : findGeneralRoot p with
  | none => simp [autoGeneralJoint,h] at hit
  | some u => exact try_general_joint_exact (by simpa [autoGeneralJoint,h] using hit : tryGeneralJoint (p,u)=some out)

def autoJointExtended (p : ThresholdModel) : Option ThresholdModel :=
  (autoReachableJoint p).orElse fun _ => (autoPivotJoint p).orElse fun _ => autoGeneralJoint p

theorem auto_joint_extended_exact {p out : ThresholdModel} (hit : autoJointExtended p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1 s < p.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  cases one : autoReachableJoint p with
  | some r =>
    have eq : r=out := by simpa [autoJointExtended,one] using hit
    exact auto_reachable_joint_exact (eq ▸ one)
  | none =>
    cases two : autoPivotJoint p with
    | some r =>
      have eq : r=out := by simpa [autoJointExtended,one,two] using hit
      exact auto_pivot_joint_exact (eq ▸ two)
    | none => exact auto_general_joint_exact (by simpa [autoJointExtended,one,two] using hit)

#print axioms general_joint_feasible
#print axioms auto_general_joint_exact
#print axioms auto_joint_extended_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

