import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmOffsetHeadCoverage
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDerivativeModel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 3500000

def headScales (rs : Ramps) : List Nat :=
  1::rs.map Prod.fst++rs.map (fun r=>2*r.1)

def multiOffsetHead (rs : Ramps) (d : Nat×Int) (bs : Charges) : Option Bool :=
  firstHeadDecision ((headScales rs).map fun scale=>offsetHeadSearch rs d scale bs)

theorem multi_offset_head_exact {rs : Ramps} {d : Nat×Int} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) {o : Bool} (hit : multiOffsetHead rs d bs=some o) :
    o=true ↔ HeadFits rs d bs := by
  obtain ⟨scale,_,hit⟩ := List.mem_map.mp (first_head_decision_mem hit)
  exact offset_head_search_exact unique hit

theorem multi_offset_head_complete {rs : Ramps} {d : Nat×Int} {bs : Charges} {scale : Nat}
    (unique : (bs.map Prod.fst).Nodup) (mem : scale∈headScales rs)
    {o : Bool} (hit : offsetHeadSearch rs d scale bs=some o) :
    multiOffsetHead rs d bs=some o := by
  have present : some o∈(headScales rs).map (fun scale=>offsetHeadSearch rs d scale bs) := by
    rw [← hit]
    exact List.mem_map_of_mem mem
  obtain ⟨a,decision⟩ := first_head_decision_some present
  change multiOffsetHead rs d bs=some a at decision
  have sa := multi_offset_head_exact unique decision
  have so := offset_head_search_exact unique hit
  have value : a=o := by cases a <;> cases o <;> simp_all
  rwa [value] at decision

def offsetHeadPass (rs : Ramps) (d : Nat×Int) (bs : Charges) : Bool :=
  multiOffsetHead rs d bs == some true

def offsetChainPass (rs : Ramps) (bs : Charges) : Bool :=
  (CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails bs).all
    (fun p=>offsetHeadPass rs p.1 p.2)

theorem offset_chain_cons (rs : Ramps) (d : Nat×Int) (bs : Charges) :
    offsetChainPass rs (d::bs)= (offsetHeadPass rs d bs && offsetChainPass rs bs) := by
  have step : CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails (d::bs) =
      (d,bs)::CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails bs := by
    simp only [CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails,List.zipIdx_cons',List.map_cons,
      List.map_map,Function.comp_def,List.drop_succ_cons,List.drop_zero]
    rfl
  simp [offsetChainPass,step]

theorem offset_chain_pass_sound {rs : Ramps} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (hit : offsetChainPass rs bs=true) :
    SampleFits rs bs := by
  apply (chain_fit_exact rs bs unique).mp
  induction bs with
  | nil => trivial
  | cons d bs ih =>
    have nd := (List.nodup_cons.mp unique).2
    rw [offset_chain_cons,Bool.and_eq_true] at hit
    have head := beq_iff_eq.mp hit.1
    exact ⟨(multi_offset_head_exact nd head).mp rfl,ih nd hit.2⟩

def offsetJointCandidate (m : Model) (bs : Charges) : Bool :=
  let cs := groupMembers m bs
  decide (2≤cs.length) && offsetChainPass (groupRamps m cs) bs

def tryOffsetJoint (p : ThresholdModel×Nat) : Option ThresholdModel :=
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  if offsetJointCandidate m bs then some (generalJointModel m bs cs,jointThreshold m cs p.1.2) else none

theorem try_offset_joint_exact {p : ThresholdModel×Nat} {out : ThresholdModel}
    (hit : tryOffsetJoint p=some out) :
    (∃ s : Nat→Int,Ternary s ∧ energy p.1.1 s<p.1.2) ↔
      ∃ s : Nat→Int,Ternary s ∧ energy out.1 s<out.2 := by
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  have passed : offsetJointCandidate m bs=true := by
    cases h : offsetJointCandidate m bs
    · change (if offsetJointCandidate m bs then _ else none)=some out at hit
      simp [h] at hit
    · rfl
  have eq : (generalJointModel m bs cs,jointThreshold m cs p.1.2)=out := by
    change (if offsetJointCandidate m bs then _ else none)=some out at hit
    simpa [passed] using hit
  have fit : SampleFits (groupRamps m cs) bs := by
    apply offset_chain_pass_sound (primitive_base_labels_nodup m p.2)
    simp only [offsetJointCandidate,Bool.and_eq_true] at passed
    exact passed.2
  rw [← eq]
  exact general_joint_feasible (members_valid m bs (primitive_names m p.2)) fit p.1.2

def findOffsetRoot (p : ThresholdModel) : Option Nat :=
  (modelNames p.1).find? (fun u=>offsetJointCandidate p.1 (primitiveBase p.1 u))

def autoOffsetJoint (p : ThresholdModel) : Option ThresholdModel :=
  (findOffsetRoot p).bind fun u=>tryOffsetJoint (p,u)

theorem auto_offset_joint_exact {p out : ThresholdModel} (hit : autoOffsetJoint p=some out) :
    (∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2) ↔
      ∃ s : Nat→Int,Ternary s ∧ energy out.1 s<out.2 := by
  cases h : findOffsetRoot p with
  | none => simp [autoOffsetJoint,h] at hit
  | some u => exact try_offset_joint_exact (by simpa [autoOffsetJoint,h] using hit :
      tryOffsetJoint (p,u)=some out)

theorem offset_chain_control :
    offsetChainPass [(20,1)] [(1,-2),(2,-4),(3,35)]=true := by decide

#print axioms multi_offset_head_exact
#print axioms multi_offset_head_complete
#print axioms offset_chain_pass_sound
#print axioms auto_offset_joint_exact
#print axioms offset_chain_control

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
