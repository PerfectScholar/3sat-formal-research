import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairJointIteration

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 3500000

theorem zero_threshold_profile (rs : Ramps) (zero : ∀ d∈rs,d.1=0) (z : Int) :
    signedProfile rs z= -(((rs.map Prod.snd).sum:Nat):Int)*(z.natAbs:Int) := by
  induction rs with
  | nil => simp [signedProfile,profile]
  | cons r rs ih =>
    have tail := ih (fun d dm=>zero d (List.mem_cons_of_mem _ dm))
    have h : r.1=0 := zero r List.mem_cons_self
    have ramp : rampValue r.1 z.natAbs= -(z.natAbs:Int) := by
      rw [h]
      simp [rampValue]
    change (r.2:Int)*rampValue r.1 z.natAbs+signedProfile rs z=_
    rw [ramp,tail]
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    ring

private theorem nonzero_abs_pair_strict (a b : Int) (ha : a≠0) (hb : b≠0) :
    (a+b).natAbs+(a-b).natAbs < 2*a.natAbs+2*b.natAbs := by
  omega

theorem zero_threshold_two_weight_not_fit {rs : Ramps} {bs : Charges}
    (zero : ∀ r∈rs,r.1=0) (positive : ∃ r∈rs,0<r.2)
    (unique : (bs.map Prod.fst).Nodup) {d e : Nat×Int} (dm : d∈bs) (em : e∈bs)
    (distinct : d.1≠e.1) (da : d.2≠0) (ea : e.2≠0) : ¬SampleFits rs bs := by
  intro fit
  let a := singleSpin d.1 1
  let b := singleSpin e.1 1
  have av : Ternary a := single_spin_ternary _ (by simp [SpinValue])
  have bv : Ternary b := single_spin_ternary _ (by simp [SpinValue])
  have disjoint : DisjointSpinSupports a b := by
    intro i
    by_cases h : i=d.1
    · exact Or.inr (by simp [b,singleSpin,h,distinct])
    · exact Or.inl (by simp [a,singleSpin,h])
  have plus := disjoint_spin_add_ternary av bv disjoint
  have minus := disjoint_spin_sub_ternary av bv disjoint
  have quad := energy_parallelogram (sampledPatch rs bs) a b
  rw [fit _ plus,fit _ minus,fit _ av,fit _ bv,field_add_spin,field_sub_spin] at quad
  have fa : fieldRows bs a=d.2 := by
    change fieldRows bs (singleSpin d.1 1)=_
    rw [field_single_row unique dm,mul_one]
  have fb : fieldRows bs b=e.2 := by
    change fieldRows bs (singleSpin e.1 1)=_
    rw [field_single_row unique em,mul_one]
  rw [fa,fb] at quad
  simp only [zero_threshold_profile rs zero] at quad
  let m : Int := ((rs.map Prod.snd).sum:Nat)
  have mp : 0<m := by
    obtain ⟨r,rm,rp⟩ := positive
    have h := List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map_of_mem (f:=Prod.snd) rm)
    change 0<(((rs.map Prod.snd).sum:Nat):Int)
    exact_mod_cast rp.trans_le h
  change -m*((d.2+e.2).natAbs:Int)+ -m*((d.2-e.2).natAbs:Int)=
    2*(-m*(d.2.natAbs:Int))+2*(-m*(e.2.natAbs:Int)) at quad
  have strict := nonzero_abs_pair_strict d.2 e.2 da ea
  have strictInt : ((d.2+e.2).natAbs:Int)+((d.2-e.2).natAbs:Int)<
      2*(d.2.natAbs:Int)+2*(e.2.natAbs:Int) := by exact_mod_cast strict
  have h := mul_lt_mul_of_pos_left strictInt mp
  linarith only [quad,h]

theorem group_ramps_zero_diag (m : Model) (cs : Members)
    (zero : ∀ r∈cs,localDiag m r.1=0) :
    groupRamps m cs=cs.map fun r=>(0,r.2.natAbs) := by
  induction cs with
  | nil => rfl
  | cons r cs ih =>
    have tail := ih (fun d dm=>zero d (List.mem_cons_of_mem _ dm))
    have z := zero r List.mem_cons_self
    change centerRamps (localDiag m r.1,r.2.natAbs)++groupRamps m cs=_
    rw [z,tail]
    simp [centerRamps]

theorem group_member_nonzero {m : Model} {bs : Charges} {r : Nat×Int}
    (mem : r∈groupMembers m bs) : r.2≠0 := by
  have hit := (List.mem_filter.mp mem).2
  simp only [memberCheck,Bool.and_eq_true] at hit
  exact bne_iff_ne.mp hit.1.2

theorem zero_diag_primitive_root_blocked (m : Model) (u : Nat)
    (zero : ∀ v∈modelNames m,localDiag m v=0)
    (two : ∃ d∈primitiveBase m u,∃ e∈primitiveBase m u,d.1≠e.1 ∧ d.2≠0 ∧ e.2≠0) :
    signPairJointCandidate m (primitiveBase m u)=false := by
  by_contra yes
  have passed : signPairJointCandidate m (primitiveBase m u)=true := by
    cases h : signPairJointCandidate m (primitiveBase m u) <;> simp_all
  have pass := (sign_pair_joint_candidate_exact m u).mp passed
  let bs := primitiveBase m u
  let cs := groupMembers m bs
  have ramps : groupRamps m cs=cs.map fun r=>(0,r.2.natAbs) :=
    group_ramps_zero_diag m cs (fun r rm=>zero r.1 (group_member_name (List.mem_map_of_mem rm)))
  have zeroR : ∀ r∈groupRamps m cs,r.1=0 := by
    intro r rm
    rw [ramps] at rm
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp rm
    rfl
  have positive : ∃ r∈groupRamps m cs,0<r.2 := by
    have nn : cs≠[] := by intro eq; have h : cs.length=0 := congrArg List.length eq; exact (Nat.ne_of_gt pass.1) h
    obtain ⟨r,rm⟩ := List.exists_mem_of_ne_nil cs nn
    have nz := group_member_nonzero rm
    exact ⟨(0,r.2.natAbs),by rw [ramps]; exact List.mem_map_of_mem rm,by omega⟩
  obtain ⟨d,dm,e,em,distinct,da,ea⟩ := two
  exact zero_threshold_two_weight_not_fit zeroR positive (primitive_base_labels_nodup m u)
    dm em distinct da ea pass.2

theorem zero_diag_two_weight_core (p : ThresholdModel)
    (zero : ∀ v∈modelNames p.1,localDiag p.1 v=0)
    (two : ∀ u∈modelNames p.1,∃ d∈primitiveBase p.1 u,∃ e∈primitiveBase p.1 u,
      d.1≠e.1 ∧ d.2≠0 ∧ e.2≠0) :
    autoSignPairJoint p=none := by
  apply (auto_sign_pair_joint_none_exact p).mpr
  rw [findSignPairRoot,List.find?_eq_none]
  intro u um
  rw [zero_diag_primitive_root_blocked p.1 u zero (two u um)]
  decide

def zeroDiagTriangle : ThresholdModel :=
  (([],[((0,1),1),((0,2),1),((1,2),1)]),0)

theorem zero_diag_triangle_stuck : autoSignPairJoint zeroDiagTriangle=none := by
  apply zero_diag_two_weight_core
  · intro v vm
    have names : modelNames zeroDiagTriangle.1=[0,1,2] := by decide
    rw [names] at vm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at vm
    rcases vm with rfl|rfl|rfl <;> decide
  · intro u um
    have names : modelNames zeroDiagTriangle.1=[0,1,2] := by decide
    rw [names] at um
    simp only [List.mem_cons,List.not_mem_nil,or_false] at um
    rcases um with rfl|rfl|rfl <;> decide

#print axioms zero_threshold_two_weight_not_fit
#print axioms zero_diag_two_weight_core
#print axioms zero_diag_triangle_stuck

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
