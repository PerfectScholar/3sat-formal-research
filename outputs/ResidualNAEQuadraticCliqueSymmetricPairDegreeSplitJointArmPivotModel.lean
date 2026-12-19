import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPivotPatch

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective

set_option maxHeartbeats 3500000

def pivotRest (bs : Charges) (d : Nat × Int) : Charges := bs.filter fun e => e != d

theorem primitive_base_nodup (m : Model) (u : Nat) : (primitiveBase m u).Nodup := by
  apply List.Nodup.of_map Prod.fst
  have eq : (primitiveBase m u).map Prod.fst=activeNeighbors m u := by
    simp [primitiveBase,coefficientRows,List.map_map,Function.comp_def]
  rw [eq]
  exact (List.nodup_dedup _).filter _

theorem pivot_rest_perm {bs : Charges} {d : Nat × Int} (unique : bs.Nodup) (mem : d ∈ bs) :
    bs.Perm (d::pivotRest bs d) := by
  unfold pivotRest
  simpa only [← unique.erase_eq_filter d] using List.perm_cons_erase mem

def groupRamps (m : Model) (cs : Members) : Ramps := normalizedRamps (groupInput m cs)

def pivotGroupData (m : Model) (bs : Charges) (cs : Members) (d : Nat × Int) : PivotRequest :=
  (groupRamps m cs,d.2,(pivotRest bs d).map Prod.snd)

def findGroupPivot (m : Model) (bs : Charges) (cs : Members) : Option (Nat × Int) :=
  bs.find? (fun d => pivotCheck (pivotGroupData m bs cs d))

def pivotJointModel (m : Model) (bs : Charges) (cs : Members) (d : Nat × Int) : Model :=
  let cleared := clearModel m (groupNames cs)
  let patch := sampledPatch (groupRamps m cs) (d::pivotRest bs d)
  (cleared.1++patch.1,cleared.2++patch.2)

theorem pivot_joint_energy {m : Model} {bs : Charges} {cs : Members} {d : Nat × Int}
    (unique : bs.Nodup) (mem : d ∈ bs) (passed : pivotCheck (pivotGroupData m bs cs d)=true)
    (s : Nat → Int) (valid : Ternary s) :
    energy (pivotJointModel m bs cs d) s=
      energy (clearModel m (groupNames cs)) s+profile (groupRamps m cs) (fieldRows bs s).natAbs := by
  have fit : PivotFits (groupRamps m cs) d.2 ((pivotRest bs d).map Prod.snd) :=
    (pivot_check_exact _).mp passed
  have patch := pivot_sample_patch (groupRamps m cs) d (pivotRest bs d) fit s valid
  have field : fieldRows bs s=fieldRows (d::pivotRest bs d) s :=
    ((pivot_rest_perm unique mem).map (fun (r : Nat × Int) => r.2*s r.1)).sum_eq
  rw [← field] at patch
  simp only [pivotJointModel,energy,List.map_append,List.sum_append,signedProfile] at patch ⊢
  linarith only [patch]

theorem pivot_joint_feasible {m : Model} {bs : Charges} {cs : Members} {d : Nat × Int}
    (valid : GroupValid m bs cs) (unique : bs.Nodup) (mem : d ∈ bs)
    (passed : pivotCheck (pivotGroupData m bs cs d)=true) (threshold : Int) :
    (∃ s : Nat → Int, Ternary s ∧ energy m s < threshold) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy (pivotJointModel m bs cs d) s < jointThreshold m cs threshold := by
  constructor
  · rintro ⟨s,hs,paid⟩
    refine ⟨s,hs,?_⟩
    have orig := group_decomposition valid s
    have lower := group_cost_lower m bs cs s hs
    rw [normalized_ramps_exact] at lower
    rw [pivot_joint_energy unique mem passed s hs,jointThreshold]
    unfold groupRamps
    omega
  · rintro ⟨s,hs,paid⟩
    let t := optimizeGroup m bs s cs
    have ht := optimize_ternary m bs s cs hs
    have orig := group_decomposition valid t
    rw [show groupCost m bs cs t = _ from optimize_attains valid s,
      show energy (clearModel m (groupNames cs)) t = _ from optimize_clear m bs cs s,
      normalized_ramps_exact] at orig
    rw [pivot_joint_energy unique mem passed s hs,jointThreshold] at paid
    unfold groupRamps at paid
    exact ⟨t,ht,by omega⟩

def tryPivotJoint (p : ThresholdModel × Nat) : Option ThresholdModel :=
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  if 2 ≤ cs.length then
    (findGroupPivot m bs cs).map fun d => (pivotJointModel m bs cs d,jointThreshold m cs p.1.2)
  else none

theorem try_pivot_joint_exact {p : ThresholdModel × Nat} {out : ThresholdModel} (hit : tryPivotJoint p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1.1 s < p.1.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  by_cases enough : 2 ≤ cs.length
  · change (if 2 ≤ cs.length then (findGroupPivot m bs cs).map _ else none)=some out at hit
    rw [ite_eq_left enough] at hit
    cases h : findGroupPivot m bs cs with
    | none => simp [h] at hit
    | some d =>
      have eq : (pivotJointModel m bs cs d,jointThreshold m cs p.1.2)=out := by simpa [h] using hit
      have member : d ∈ bs := List.mem_of_find?_eq_some h
      have good : pivotCheck (pivotGroupData m bs cs d)=true :=
        List.find?_some (p := fun d => pivotCheck (pivotGroupData m bs cs d)) h
      rw [← eq]
      exact pivot_joint_feasible (members_valid m bs (primitive_names m p.2)) (primitive_base_nodup m p.2) member good p.1.2
  · change (if 2 ≤ cs.length then _ else none)=some out at hit
    simp [enough] at hit

def findPivotRoot (p : ThresholdModel) : Option Nat :=
  (modelNames p.1).find? (fun u => (tryPivotJoint (p,u)).isSome)

def autoPivotJoint (p : ThresholdModel) : Option ThresholdModel :=
  (findPivotRoot p).bind fun u => tryPivotJoint (p,u)

theorem auto_pivot_joint_exact {p out : ThresholdModel} (hit : autoPivotJoint p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1 s < p.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  cases h : findPivotRoot p with
  | none => simp [autoPivotJoint,h] at hit
  | some u =>
    exact try_pivot_joint_exact (by simpa [autoPivotJoint,h] using hit : tryPivotJoint (p,u)=some out)

#print axioms pivot_joint_energy
#print axioms pivot_joint_feasible
#print axioms auto_pivot_joint_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

