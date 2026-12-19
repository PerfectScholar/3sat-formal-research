import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCenteredCheck
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCenteredWidth

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 3500000

def nearestCoarse (r : Nat) (w : Int) : Int :=
  divideSigned (if w<0 then w-(r:Int) else w+(r:Int)) (2*r)

def splitGridRow (r : Nat) (d : Nat × Int) : GridRow :=
  let c := nearestCoarse r d.2
  (d.1,c,d.2-2*(r:Int)*c)

def splitGrid (r : Nat) (bs : Charges) : GridRows := bs.map (splitGridRow r)

theorem split_grid_row_join (r : Nat) (d : Nat × Int) :
    joinGridRow r (splitGridRow r d)=d := by
  rcases d with ⟨v,w⟩
  simp [joinGridRow,splitGridRow]

theorem split_grid_join (r : Nat) (bs : Charges) : gridJoined r (splitGrid r bs)=bs := by
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    change joinGridRow r (splitGridRow r d)::gridJoined r (splitGrid r bs)=d::bs
    rw [split_grid_row_join,ih]

def centeredRadiusCheck (rs : Ramps) (bs : Charges) (r : Nat) : Bool :=
  let split := splitGrid r bs
  let n := baseRadius (gridCoarse split)
  let fine := baseRadius (gridFine split)
  decide (0<n) && decide (fine≤r) && centeredProfileCheck rs r n

theorem centered_radius_check_sound {rs : Ramps} {bs : Charges} {r : Nat}
    (passed : centeredRadiusCheck rs bs r=true) : SampleFits rs bs := by
  let split := splitGrid r bs
  let n := baseRadius (gridCoarse split)
  change (decide (0<n) && decide (baseRadius (gridFine split)≤r) &&
    centeredProfileCheck rs r n)=true at passed
  simp only [Bool.and_eq_true,decide_eq_true_eq] at passed
  have e := centered_grid_sample_fit (centered_profile_check_sound passed.2) split le_rfl passed.1.2
  rwa [split_grid_join] at e

def centeredSearch (rs : Ramps) (bs : Charges) : Bool :=
  (rs.map Prod.fst).any (centeredRadiusCheck rs bs)

theorem centered_search_sound {rs : Ramps} {bs : Charges}
    (passed : centeredSearch rs bs=true) : SampleFits rs bs := by
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp passed
  exact centered_radius_check_sound hp

def centeredJointCandidate (m : Model) (bs : Charges) : Bool :=
  let cs := groupMembers m bs
  decide (2≤cs.length) && centeredSearch (groupRamps m cs) bs

def tryCenteredJoint (p : ThresholdModel × Nat) : Option ThresholdModel :=
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  if centeredJointCandidate m bs then some (generalJointModel m bs cs,jointThreshold m cs p.1.2) else none

theorem try_centered_joint_exact {p : ThresholdModel × Nat} {out : ThresholdModel}
    (hit : tryCenteredJoint p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1.1 s < p.1.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  have passed : centeredJointCandidate m bs=true := by
    cases h : centeredJointCandidate m bs
    · change (if centeredJointCandidate m bs then _ else none)=some out at hit
      simp [h] at hit
    · rfl
  have e : (generalJointModel m bs cs,jointThreshold m cs p.1.2)=out := by
    change (if centeredJointCandidate m bs then _ else none)=some out at hit
    simpa [passed] using hit
  change (decide (2≤cs.length) && centeredSearch (groupRamps m cs) bs)=true at passed
  simp only [Bool.and_eq_true,decide_eq_true_eq] at passed
  have fit := centered_search_sound passed.2
  rw [← e]
  exact general_joint_feasible (members_valid m bs (primitive_names m p.2)) fit p.1.2

def findCenteredRoot (p : ThresholdModel) : Option Nat :=
  (modelNames p.1).find? fun u => centeredJointCandidate p.1 (primitiveBase p.1 u)

def autoCenteredJoint (p : ThresholdModel) : Option ThresholdModel :=
  (findCenteredRoot p).bind fun u => tryCenteredJoint (p,u)

theorem auto_centered_joint_exact {p out : ThresholdModel} (hit : autoCenteredJoint p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1 s < p.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  cases h : findCenteredRoot p with
  | none => simp [autoCenteredJoint,h] at hit
  | some u =>
    exact try_centered_joint_exact (by simpa [autoCenteredJoint,h] using hit : tryCenteredJoint (p,u)=some out)

#print axioms split_grid_join
#print axioms centered_radius_check_sound
#print axioms auto_centered_joint_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

