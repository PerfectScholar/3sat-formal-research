import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmModel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
open scoped BigOperators

set_option maxHeartbeats 3500000

def modelNames (m : Model) : List Nat :=
  (m.1.map Prod.fst ++ m.2.flatMap (fun w => [w.1.1,w.1.2])).dedup

theorem incident_name {m : Model} {u : Nat} {d : Nat × Int} (h : d ∈ incidentRows m u) :
    d.1 ∈ modelNames m := by
  obtain ⟨w,hw,hd⟩ := List.mem_flatMap.mp h
  apply List.mem_dedup.mpr
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨w,hw,?_⟩
  unfold neighborRow at hd
  split at hd
  · split at hd
    · simp at hd
    · rcases List.mem_singleton.mp hd with rfl
      simp
  · split at hd
    · rcases List.mem_singleton.mp hd with rfl
      simp
    · simp at hd

theorem active_name {m : Model} {u v : Nat} (h : v ∈ activeNeighbors m u) : v ∈ modelNames m := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_filter.mp h).1)
  exact incident_name hd

def divideSigned (x : Int) (d : Nat) : Int :=
  if x < 0 then -((x.natAbs/d : Nat):Int) else ((x.natAbs/d : Nat):Int)

def signedRatio (x y : Int) : Int := divideSigned (if y < 0 then -x else x) y.natAbs

def coefficientRows (m : Model) (u : Nat) : Charges :=
  (activeNeighbors m u).map fun v => (v,coeff m u v)

def baseDivisor (bs : Charges) : Nat := (bs.map fun d => d.2.natAbs).foldr Nat.gcd 0

def primitiveBase (m : Model) (u : Nat) : Charges :=
  let bs := coefficientRows m u
  let g := baseDivisor bs
  bs.map fun d => (d.1,divideSigned d.2 g)

theorem primitive_names (m : Model) (u : Nat) :
    ∀ d ∈ primitiveBase m u, d.1 ∈ modelNames m := by
  intro d h
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  exact active_name hv

def candidateMember (m : Model) (bs : Charges) (u : Nat) : Nat × Int :=
  let key := bs.headD (0,0)
  (u,signedRatio (coeff m u key.1) key.2)

def memberCheck (m : Model) (bs : Charges) (r : Nat × Int) : Bool :=
  (!((bs.map Prod.fst).contains r.1)) && (r.2 != 0) &&
    (modelNames m).all (fun v => coeff m r.1 v == r.2*signedWeight bs v)

def groupMembers (m : Model) (bs : Charges) : Members :=
  ((modelNames m).map (candidateMember m bs)).filter (memberCheck m bs)

theorem member_names (m : Model) (bs : Charges) :
    groupNames (groupMembers m bs) =
      (modelNames m).filter (fun u => memberCheck m bs (candidateMember m bs u)) := by
  unfold groupMembers groupNames
  generalize modelNames m = ns
  induction ns with
  | nil => rfl
  | cons u ns ih =>
    by_cases h : memberCheck m bs (candidateMember m bs u)=true
    · simp only [List.map_cons,List.filter_cons,h,ite_true,ih]
      rfl
    · simp only [List.map_cons,List.filter_cons,h,Bool.false_eq_true,ite_false,ih]

theorem member_field {m : Model} {bs : Charges} {r : Nat × Int}
    (covers : ∀ d ∈ bs, d.1 ∈ modelNames m) (passes : memberCheck m bs r=true) (s : Nat → Int) :
    fieldRows (incidentRows m r.1) s = r.2*fieldRows bs s := by
  have check := passes
  simp only [memberCheck,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at check
  let keys := (modelNames m).toFinset
  have first := grouped_field (incidentRows m r.1) keys s
    (fun d hd => List.mem_toFinset.mpr (incident_name hd))
  have second := grouped_field bs keys s (fun d hd => List.mem_toFinset.mpr (covers d hd))
  rw [← first,← second,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have eq := check.2 v (List.mem_toFinset.mp hv)
  change coeff m r.1 v*s v = _
  rw [eq]
  ring

theorem members_valid (m : Model) (bs : Charges) (covers : ∀ d ∈ bs, d.1 ∈ modelNames m) :
    GroupValid m bs (groupMembers m bs) := by
  refine ⟨?_,?_,?_⟩
  · rw [member_names]
    exact (List.nodup_dedup _).filter _
  · intro d hd hc
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp hc
    have pass := (List.mem_filter.mp hr).2
    have away : r.1 ∉ bs.map Prod.fst := by
      simp only [memberCheck,Bool.and_eq_true] at pass
      have p := pass.1.1
      intro h
      have yes := List.contains_iff_mem.mpr h
      rw [yes] at p
      simp at p
    exact away (List.mem_map.mpr ⟨d,hd,eq.symm⟩)
  · intro r hr
    exact member_field covers (List.mem_filter.mp hr).2

def jointCandidate (m : Model) (bs : Charges) : Bool :=
  decide (2 ≤ (groupMembers m bs).length) &&
    scaledCheck (groupInput m (groupMembers m bs),baseRadius bs)

def tryJoint (p : ThresholdModel × Nat) : Option ThresholdModel :=
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  if jointCandidate m bs then some (jointModel m bs cs,jointThreshold m cs p.1.2)
  else none

theorem try_joint_exact {p : ThresholdModel × Nat} {out : ThresholdModel} (hit : tryJoint p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1.1 s < p.1.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  let m := p.1.1
  let bs := primitiveBase m p.2
  let cs := groupMembers m bs
  have passed : jointCandidate m bs = true := by
    cases h : jointCandidate m bs
    · change (if jointCandidate m bs then _ else none)=some out at hit
      simp [h] at hit
    · rfl
  have e : (jointModel m bs cs,jointThreshold m cs p.1.2)=out := by
    change (if jointCandidate m bs then _ else none)=some out at hit
    simpa [passed] using hit
  have closed : scaledCheck (groupInput m cs,baseRadius bs)=true := by
    simp only [jointCandidate,Bool.and_eq_true] at passed
    exact passed.2
  rw [← e]
  exact joint_feasible (members_valid m bs (primitive_names m p.2)) closed p.1.2

def findJointRoot (p : ThresholdModel) : Option Nat :=
  (modelNames p.1).find? fun u => jointCandidate p.1 (primitiveBase p.1 u)

def autoJoint (p : ThresholdModel) : Option ThresholdModel :=
  (findJointRoot p).bind fun u => tryJoint (p,u)

theorem auto_joint_exact {p out : ThresholdModel} (hit : autoJoint p=some out) :
    (∃ s : Nat → Int, Ternary s ∧ energy p.1 s < p.2) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy out.1 s < out.2 := by
  cases h : findJointRoot p with
  | none => simp [autoJoint,h] at hit
  | some u => exact try_joint_exact (by simpa [autoJoint,h] using hit : tryJoint (p,u)=some out)

#print axioms member_field
#print axioms members_valid
#print axioms try_joint_exact
#print axioms auto_joint_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

