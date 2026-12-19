import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPrimitiveSquare

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective

set_option maxHeartbeats 3500000

def reachData (m : Model) (bs : Charges) (cs : Members) : ReachRequest :=
  (normalizedRamps (groupInput m cs),bs.map Prod.snd)

def reachSlope (m : Model) (bs : Charges) (cs : Members) : Nat :=
  integralSlope (reachData m bs cs).1 (reachData m bs cs).2

def reachableJointModel (m : Model) (bs : Charges) (cs : Members) : Model :=
  let cleared := clearModel m (groupNames cs)
  (cleared.1,cleared.2++squareRows bs (reachSlope m bs cs))

theorem reachable_model_energy (m : Model) (bs : Charges) (cs : Members) (s : Nat → Int) :
    energy (reachableJointModel m bs cs) s =
      energy (clearModel m (groupNames cs)) s-(reachSlope m bs cs:Int)*(fieldRows bs s)^2 := by
  simp only [reachableJointModel,energy,List.map_append,List.sum_append,square_rows_energy]
  ring

theorem reachable_group_value {m : Model} {bs : Charges} {cs : Members} (primitive : baseDivisor bs=1)
    (check : reachableCheck (reachData m bs cs)=true) (s : Nat → Int) (valid : Ternary s) :
    centerListValue (groupInput m cs) (fieldRows bs s).natAbs =
      listOffset (groupInput m cs)-(reachSlope m bs cs:Int)*(fieldRows bs s)^2 := by
  have gcd : listGcd ((bs.map Prod.snd).map Int.natAbs)=1 := by
    simpa [baseDivisor,listGcd,List.map_map,Function.comp_def] using primitive
  have exactFit := primitive_square_integral gcd ((reachable_check_exact _).mp check)
    (fieldRows bs s) (actual_field_values bs s valid)
  rw [normalized_ramps_exact]
  change profile (normalizedRamps (groupInput m cs)) (fieldRows bs s).natAbs =
    -(reachSlope m bs cs:Int)*(fieldRows bs s)^2 at exactFit
  rw [exactFit]
  ring

theorem reachable_joint_feasible {m : Model} {bs : Charges} {cs : Members} (valid : GroupValid m bs cs)
    (primitive : baseDivisor bs=1) (closed : reachableCheck (reachData m bs cs)=true) (threshold : Int) :
    (∃ s : Nat → Int, Ternary s ∧ energy m s < threshold) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy (reachableJointModel m bs cs) s < jointThreshold m cs threshold := by
  constructor
  · rintro ⟨s,hs,paid⟩
    refine ⟨s,hs,?_⟩
    have orig := group_decomposition valid s
    have lower := group_cost_lower m bs cs s hs
    rw [reachable_group_value primitive closed s hs] at lower
    rw [reachable_model_energy,jointThreshold]
    omega
  · rintro ⟨s,hs,paid⟩
    let t := optimizeGroup m bs s cs
    have ht := optimize_ternary m bs s cs hs
    have orig := group_decomposition valid t
    rw [show groupCost m bs cs t = _ from optimize_attains valid s,
      show energy (clearModel m (groupNames cs)) t = _ from optimize_clear m bs cs s,
      reachable_group_value primitive closed s hs] at orig
    rw [reachable_model_energy,jointThreshold] at paid
    exact ⟨t,ht,by omega⟩

def reachableJointCandidate (m : Model) (bs : Charges) : Bool :=
  let cs := groupMembers m bs
  decide (2 ≤ cs.length) && (baseDivisor bs == 1) && reachableCheck (reachData m bs cs)

def tryReachableJoint (p : ThresholdModel × Nat) : Option ThresholdModel :=
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  if reachableJointCandidate m bs then some (reachableJointModel m bs cs,jointThreshold m cs p.1.2)
  else none

theorem try_reachable_joint_exact {p : ThresholdModel × Nat} {out : ThresholdModel}
    (hit : tryReachableJoint p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1.1 s < p.1.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  have passed : reachableJointCandidate m bs = true := by
    cases h : reachableJointCandidate m bs
    · change (if reachableJointCandidate m bs then _ else none)=some out at hit
      simp [h] at hit
    · rfl
  have e : (reachableJointModel m bs cs,jointThreshold m cs p.1.2)=out := by
    change (if reachableJointCandidate m bs then _ else none)=some out at hit
    simpa [passed] using hit
  have checks : (2 ≤ cs.length ∧ baseDivisor bs=1) ∧ reachableCheck (reachData m bs cs)=true := by
    simpa [reachableJointCandidate,cs,Bool.and_eq_true] using passed
  rw [← e]
  exact reachable_joint_feasible (members_valid m bs (primitive_names m p.2)) checks.1.2 checks.2 p.1.2

def findReachableRoot (p : ThresholdModel) : Option Nat :=
  (modelNames p.1).find? fun u => reachableJointCandidate p.1 (primitiveBase p.1 u)

def autoReachableJoint (p : ThresholdModel) : Option ThresholdModel :=
  (findReachableRoot p).bind fun u => tryReachableJoint (p,u)

theorem auto_reachable_joint_exact {p out : ThresholdModel} (hit : autoReachableJoint p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1 s < p.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  cases h : findReachableRoot p with
  | none => simp [autoReachableJoint,h] at hit
  | some u =>
    exact try_reachable_joint_exact (by simpa [autoReachableJoint,h] using hit : tryReachableJoint (p,u)=some out)

theorem group_empty_base (m : Model) : groupMembers m []=[] := by
  unfold groupMembers
  generalize modelNames m = ns
  induction ns with
  | nil => rfl
  | cons u ns ih => simp [candidateMember,signedRatio,divideSigned,memberCheck,ih]

theorem reachable_candidate_covers (m : Model) (u : Nat) (h : jointCandidate m (primitiveBase m u)=true) :
    reachableJointCandidate m (primitiveBase m u)=true := by
  let bs := primitiveBase m u
  let cs := groupMembers m bs
  have old : 2 ≤ cs.length ∧ scaledCheck (groupInput m cs,baseRadius bs)=true := by
    simpa [jointCandidate,cs,bs,Bool.and_eq_true] using h
  have nonempty : bs ≠ [] := by
    intro empty
    have len := old.1
    rw [show cs = groupMembers m bs by rfl,empty,group_empty_base] at len
    simp at len
  have gcd := primitive_base_gcd m u nonempty
  have interval := (scaled_check_exact _).mp old.2
  have fits : ReachableSquare (reachData m bs cs).1 (reachData m bs cs).2 := by
    apply (canonical_reachable_square ..).mp
    refine ⟨1,(slope (normalizedRamps (groupInput m cs)):Int),by decide,?_⟩
    intro x hx
    have bound := values_bound _ hx
    have cap : fieldLimit (reachData m bs cs).2=baseRadius bs := by
      simp [reachData,fieldLimit,baseRadius,List.map_map,Function.comp_def]
    rw [cap] at bound
    have eq := interval x.natAbs bound
    rw [normalized_ramps_exact] at eq
    unfold FitsSquare reachData
    linarith only [eq]
  have closed := (reachable_check_exact _).mpr fits
  simp [reachableJointCandidate,bs,cs,old.1,gcd,closed]

#print axioms reachable_group_value
#print axioms reachable_joint_feasible
#print axioms auto_reachable_joint_exact
#print axioms reachable_candidate_covers

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

