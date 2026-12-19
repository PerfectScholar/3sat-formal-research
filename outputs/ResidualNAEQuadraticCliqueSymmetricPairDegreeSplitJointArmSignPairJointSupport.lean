import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairJoint

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 3500000

theorem model_name_iff {m : Model} {u : Nat} :
    u∈modelNames m↔(∃ d∈m.1,d.1=u)∨∃ w∈m.2,w.1.1=u∨w.1.2=u := by
  simp [modelNames,List.mem_map,List.mem_flatMap,eq_comm]

theorem clear_model_names {m : Model} {us : List Nat} {u : Nat}
    (mem : u∈modelNames (clearModel m us)) : u∈modelNames m ∧ u∉us := by
  rcases model_name_iff.mp mem with ⟨d,dm,rfl⟩ | ⟨w,wm,eq⟩
  · obtain ⟨inOld,away⟩ := List.mem_filter.mp dm
    exact ⟨model_name_iff.mpr (Or.inl ⟨d,inOld,rfl⟩),by simpa [List.contains_iff_mem] using away⟩
  · obtain ⟨inOld,away⟩ := List.mem_filter.mp wm
    have off : w.1.1∉us ∧ w.1.2∉us := by simpa [Bool.and_eq_true,List.contains_iff_mem] using away
    refine ⟨model_name_iff.mpr (Or.inr ⟨w,inOld,eq⟩),?_⟩
    rcases eq with rfl|rfl
    · exact off.1
    · exact off.2

theorem sampled_patch_names {rs : Ramps} {bs : Charges} {u : Nat}
    (mem : u∈modelNames (sampledPatch rs bs)) : ∃ d∈bs,d.1=u := by
  rcases model_name_iff.mp mem with ⟨d,dm,eq⟩ | ⟨w,wm,eq⟩
  · obtain ⟨a,am,rfl⟩ := List.mem_map.mp dm
    exact ⟨a,am,eq⟩
  · obtain ⟨p,pm,rfl⟩ := List.mem_map.mp wm
    have h := sampled_pair_members pm
    rcases eq with first | second
    · exact ⟨p.1,h.1,first⟩
    · exact ⟨p.2,h.2,second⟩

theorem append_model_names (m n : Model) (u : Nat) :
    u∈modelNames (m.1++n.1,m.2++n.2)↔u∈modelNames m∨u∈modelNames n := by
  simp only [model_name_iff,List.mem_append]
  constructor
  · rintro (⟨d,dm|dn,eq⟩ | ⟨w,wm|wn,eq⟩)
    · exact Or.inl (Or.inl ⟨d,dm,eq⟩)
    · exact Or.inr (Or.inl ⟨d,dn,eq⟩)
    · exact Or.inl (Or.inr ⟨w,wm,eq⟩)
    · exact Or.inr (Or.inr ⟨w,wn,eq⟩)
  · rintro ((⟨d,dm,eq⟩ | ⟨w,wm,eq⟩) | (⟨d,dn,eq⟩ | ⟨w,wn,eq⟩))
    · exact Or.inl ⟨d,Or.inl dm,eq⟩
    · exact Or.inr ⟨w,Or.inl wm,eq⟩
    · exact Or.inl ⟨d,Or.inr dn,eq⟩
    · exact Or.inr ⟨w,Or.inr wn,eq⟩

theorem general_joint_support {m : Model} {bs : Charges} {cs : Members}
    (covers : ∀ d∈bs,d.1∈modelNames m) (valid : GroupValid m bs cs) {u : Nat}
    (mem : u∈modelNames (generalJointModel m bs cs)) :
    u∈modelNames m ∧ u∉groupNames cs := by
  rcases (append_model_names (clearModel m (groupNames cs)) (sampledPatch (groupRamps m cs) bs) u).mp mem with clear | patch
  · exact clear_model_names clear
  · obtain ⟨d,dm,rfl⟩ := sampled_patch_names patch
    exact ⟨covers d dm,valid.2.1 d dm⟩

theorem group_member_name {m : Model} {bs : Charges} {u : Nat}
    (mem : u∈groupNames (groupMembers m bs)) : u∈modelNames m := by
  rw [member_names] at mem
  exact (List.mem_filter.mp mem).1

theorem try_sign_pair_joint_support {p : ThresholdModel×Nat} {out : ThresholdModel}
    (hit : trySignPairJoint p=some out) {u : Nat} (mem : u∈modelNames out.1) :
    u∈modelNames p.1.1 ∧ u∉groupNames (groupMembers p.1.1 (primitiveBase p.1.1 p.2)) := by
  obtain ⟨_,_,eq⟩ := try_sign_pair_joint_output hit
  rw [eq] at mem
  exact general_joint_support (primitive_names p.1.1 p.2)
    (members_valid p.1.1 _ (primitive_names p.1.1 p.2)) mem

theorem try_sign_pair_joint_strict {p : ThresholdModel×Nat} {out : ThresholdModel}
    (hit : trySignPairJoint p=some out) : (modelNames out.1).length<(modelNames p.1.1).length := by
  obtain ⟨positive,_,_⟩ := try_sign_pair_joint_output hit
  let names := groupNames (groupMembers p.1.1 (primitiveBase p.1.1 p.2))
  have nn : names≠[] := by
    intro eq
    have len : names.length=0 := congrArg List.length eq
    change ((groupMembers p.1.1 (primitiveBase p.1.1 p.2)).map Prod.fst).length=0 at len
    rw [List.length_map] at len
    exact (Nat.ne_of_gt positive) len
  obtain ⟨u,um⟩ := List.exists_mem_of_ne_nil names nn
  have sub : (modelNames out.1).toFinset⊆(modelNames p.1.1).toFinset :=
    fun v vm=>List.mem_toFinset.mpr (try_sign_pair_joint_support hit (List.mem_toFinset.mp vm)).1
  have strict : (modelNames out.1).toFinset⊂(modelNames p.1.1).toFinset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
    intro eq
    have old : u∈(modelNames p.1.1).toFinset := List.mem_toFinset.mpr (group_member_name um)
    rw [← eq] at old
    exact (try_sign_pair_joint_support hit (List.mem_toFinset.mp old)).2 um
  have card := Finset.card_lt_card strict
  have nd1 : (modelNames out.1).Nodup := List.nodup_dedup _
  have nd2 : (modelNames p.1.1).Nodup := List.nodup_dedup _
  rw [List.toFinset_card_of_nodup nd1,List.toFinset_card_of_nodup nd2] at card
  exact card

theorem auto_sign_pair_joint_strict {p out : ThresholdModel}
    (hit : autoSignPairJoint p=some out) : (modelNames out.1).length<(modelNames p.1).length := by
  cases h : findSignPairRoot p with
  | none => simp [autoSignPairJoint,h] at hit
  | some u => exact try_sign_pair_joint_strict (by simpa [autoSignPairJoint,h] using hit :
      trySignPairJoint (p,u)=some out)

theorem auto_sign_pair_joint_support {p out : ThresholdModel} (hit : autoSignPairJoint p=some out) {u : Nat}
    (mem : u∈modelNames out.1) : u∈modelNames p.1 := by
  cases h : findSignPairRoot p with
  | none => simp [autoSignPairJoint,h] at hit
  | some v => exact (try_sign_pair_joint_support (by simpa [autoSignPairJoint,h] using hit :
      trySignPairJoint (p,v)=some out) mem).1

#print axioms try_sign_pair_joint_support
#print axioms auto_sign_pair_joint_strict
#print axioms auto_sign_pair_joint_support

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
