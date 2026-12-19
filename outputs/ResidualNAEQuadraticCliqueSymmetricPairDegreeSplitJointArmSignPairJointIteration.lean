import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairJointEnvelope

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 3500000

def modelRowCount (m : Model) : Nat := m.1.length+m.2.length

theorem model_names_subset_length {m q : Model} (sub : ∀ u∈modelNames q,u∈modelNames m) :
    (modelNames q).length≤(modelNames m).length := by
  have fin : (modelNames q).toFinset⊆(modelNames m).toFinset :=
    fun u um=>List.mem_toFinset.mpr (sub u (List.mem_toFinset.mp um))
  have card := Finset.card_le_card fin
  have nd1 : (modelNames q).Nodup := List.nodup_dedup _
  have nd2 : (modelNames m).Nodup := List.nodup_dedup _
  rw [List.toFinset_card_of_nodup nd1,List.toFinset_card_of_nodup nd2] at card
  exact card

theorem primitive_base_length_le (m : Model) (u : Nat) :
    (primitiveBase m u).length≤(modelNames m).length := by
  let ns := (primitiveBase m u).map Prod.fst
  have sub : ns.toFinset⊆(modelNames m).toFinset := by
    intro v vm
    obtain ⟨d,dm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp vm)
    exact List.mem_toFinset.mpr (primitive_names m u d dm)
  have card := Finset.card_le_card sub
  have nd : (modelNames m).Nodup := List.nodup_dedup _
  rw [List.toFinset_card_of_nodup (primitive_base_labels_nodup m u),List.toFinset_card_of_nodup nd] at card
  simpa [ns] using card

theorem sampled_pairs_length_le {α : Type} (bs : List α) :
    (CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.pairs bs).length≤bs.length*bs.length := by
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    rw [CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.pairs_cons,List.length_append,List.length_map,List.length_cons]
    nlinarith

theorem try_sign_pair_joint_row_count {p : ThresholdModel×Nat} {out : ThresholdModel}
    (hit : trySignPairJoint p=some out) :
    modelRowCount out.1≤modelRowCount p.1.1+(modelNames p.1.1).length+(modelNames p.1.1).length*(modelNames p.1.1).length := by
  obtain ⟨_,_,eq⟩ := try_sign_pair_joint_output hit
  let n := (modelNames p.1.1).length
  let bs := primitiveBase p.1.1 p.2
  let cs := groupMembers p.1.1 bs
  have len : bs.length≤n := primitive_base_length_le p.1.1 p.2
  have pairs := (sampled_pairs_length_le bs).trans (Nat.mul_le_mul len len)
  have a := List.length_filter_le (p:=fun d : Nat×Int=>!(groupNames cs).contains d.1) p.1.1.1
  have b := List.length_filter_le (p:=fun w : Coupling=>!(groupNames cs).contains w.1.1 && !(groupNames cs).contains w.1.2) p.1.1.2
  rw [eq]
  change modelRowCount (generalJointModel p.1.1 bs cs)≤modelRowCount p.1.1+n+n*n
  simp only [modelRowCount,generalJointModel,clearModel,sampledPatch,List.length_append,List.length_map]
  omega

theorem auto_sign_pair_joint_row_count {p out : ThresholdModel} (hit : autoSignPairJoint p=some out) :
    modelRowCount out.1≤modelRowCount p.1+(modelNames p.1).length+(modelNames p.1).length*(modelNames p.1).length := by
  cases h : findSignPairRoot p with
  | none => simp [autoSignPairJoint,h] at hit
  | some u => exact try_sign_pair_joint_row_count (by simpa [autoSignPairJoint,h] using hit :
      trySignPairJoint (p,u)=some out)

def signPairAdvance (p : ThresholdModel) : ThresholdModel := (autoSignPairJoint p).getD p

def signPairNormalize (p : ThresholdModel) : ThresholdModel := (signPairAdvance^[ (modelNames p.1).length ]) p

theorem sign_pair_advance_exact (p : ThresholdModel) :
    (∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2)↔
      ∃ s : Nat→Int,Ternary s ∧ energy (signPairAdvance p).1 s<(signPairAdvance p).2 := by
  cases h : autoSignPairJoint p with
  | none => simp [signPairAdvance,h]
  | some q => simpa [signPairAdvance,h] using auto_sign_pair_joint_exact h

theorem sign_pair_iterates_exact (p : ThresholdModel) (k : Nat) :
    (∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2)↔
      ∃ s : Nat→Int,Ternary s ∧ energy ((signPairAdvance^[k]) p).1 s<((signPairAdvance^[k]) p).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (sign_pair_advance_exact _)

theorem sign_pair_normalize_exact (p : ThresholdModel) :
    (∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2)↔
      ∃ s : Nat→Int,Ternary s ∧ energy (signPairNormalize p).1 s<(signPairNormalize p).2 :=
  sign_pair_iterates_exact p _

theorem sign_pair_iterate_fixed {p : ThresholdModel} (fixed : autoSignPairJoint p=none) (k : Nat) :
    (signPairAdvance^[k]) p=p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih]; simp [signPairAdvance,fixed]

theorem sign_pair_iterate_terminal (p : ThresholdModel) (k : Nat) (enough : (modelNames p.1).length≤k) :
    autoSignPairJoint ((signPairAdvance^[k]) p)=none := by
  induction k generalizing p with
  | zero =>
    cases h : autoSignPairJoint p with
    | none => exact h
    | some q => have lt := auto_sign_pair_joint_strict h; omega
  | succ k ih =>
    cases h : autoSignPairJoint p with
    | none => rw [sign_pair_iterate_fixed h]; exact h
    | some q =>
      have lt := auto_sign_pair_joint_strict h
      rw [Function.iterate_succ_apply]
      change autoSignPairJoint ((signPairAdvance^[k]) (signPairAdvance p))=none
      have eq : signPairAdvance p=q := by simp [signPairAdvance,h]
      rw [eq]
      exact ih q (by omega)

theorem sign_pair_normalize_terminal (p : ThresholdModel) : autoSignPairJoint (signPairNormalize p)=none :=
  sign_pair_iterate_terminal p _ le_rfl

theorem sign_pair_normalize_obstruction (p : ThresholdModel) :
    ∀ u∈modelNames (signPairNormalize p).1,
      ¬(0<(groupMembers (signPairNormalize p).1 (primitiveBase (signPairNormalize p).1 u)).length ∧
        SampleFits (groupRamps (signPairNormalize p).1 (groupMembers (signPairNormalize p).1
          (primitiveBase (signPairNormalize p).1 u))) (primitiveBase (signPairNormalize p).1 u)) :=
  (find_sign_pair_root_none_exact _).mp ((auto_sign_pair_joint_none_exact _).mp (sign_pair_normalize_terminal p))

theorem sign_pair_iterate_bounds (p : ThresholdModel) (k : Nat) :
    let q := (signPairAdvance^[k]) p
    thresholdEnvelope q (thresholdRadius p) ∧ modelCoefficientBound q.1 (12*thresholdRadius p) ∧
      (∀ u∈modelNames q.1,u∈modelNames p.1) ∧
      modelRowCount q.1≤modelRowCount p.1+k*((modelNames p.1).length+(modelNames p.1).length*(modelNames p.1).length) := by
  induction k with
  | zero =>
    exact ⟨threshold_radius_envelope p,initial_model_coefficient_bound p,fun _ h=>h,by simp⟩
  | succ k ih =>
    let q := (signPairAdvance^[k]) p
    have old : thresholdEnvelope q (thresholdRadius p) ∧ modelCoefficientBound q.1 (12*thresholdRadius p) ∧
        (∀ u∈modelNames q.1,u∈modelNames p.1) ∧
        modelRowCount q.1≤modelRowCount p.1+k*((modelNames p.1).length+(modelNames p.1).length*(modelNames p.1).length) := ih
    obtain ⟨env,coeff,support,rows⟩ := old
    rw [Function.iterate_succ_apply']
    change thresholdEnvelope (signPairAdvance q) (thresholdRadius p) ∧
      modelCoefficientBound (signPairAdvance q).1 (12*thresholdRadius p) ∧
      (∀ u∈modelNames (signPairAdvance q).1,u∈modelNames p.1) ∧ _
    cases h : autoSignPairJoint q with
    | none =>
      have eq : signPairAdvance q=q := by simp [signPairAdvance,h]
      rw [eq]
      refine ⟨env,coeff,support,?_⟩
      rw [Nat.add_mul]
      omega
    | some next =>
      have eq : signPairAdvance q=next := by simp [signPairAdvance,h]
      rw [eq]
      refine ⟨auto_sign_pair_joint_envelope h env,auto_sign_pair_joint_coefficient_bound h env coeff,
        fun u um=>support u (auto_sign_pair_joint_support h um),?_⟩
      have names := model_names_subset_length support
      have delta := auto_sign_pair_joint_row_count h
      have square := Nat.mul_le_mul names names
      rw [Nat.add_mul]
      omega

#print axioms try_sign_pair_joint_row_count
#print axioms sign_pair_normalize_exact
#print axioms sign_pair_normalize_terminal
#print axioms sign_pair_normalize_obstruction
#print axioms sign_pair_iterate_bounds

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
