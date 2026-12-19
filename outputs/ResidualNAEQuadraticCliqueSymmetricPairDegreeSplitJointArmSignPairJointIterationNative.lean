import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairJointIteration
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairJointNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime autoSignPairJoint

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev M := encPair Ds Ws
private abbrev H := encPair M I

theorem model_abs_mass_poly : ComputableInPolyTime modelAbsMass M N := by
  let u := binary_sum.comp ((map (intBin_natAbs.comp (snd N I))).comp (fst Ds Ws))
  let w := binary_sum.comp ((map (intBin_natAbs.comp (snd (encPair N N) I))).comp (snd Ds Ws))
  exact binary_add' u w

theorem threshold_radius_poly : ComputableInPolyTime thresholdRadius H N :=
  binary_add' (model_abs_mass_poly.comp (fst M I)) (intBin_natAbs.comp (snd M I))

theorem sign_pair_advance_poly : ComputableInPolyTime signPairAdvance H H :=
  optionGetDWithInput auto_sign_pair_joint_poly id'

private def signPairLoopWidth (p : ThresholdModel) : Nat :=
  (H p).length+(Ns (modelNames p.1)).length+(N (12*thresholdRadius p)).length+1

private def signPairLoopRows (n : Nat) : Nat := 2*n+n*(n+n*n)

private def signPairLoopBudget (p : ThresholdModel) : Nat :=
  let n := signPairLoopWidth p
  6*(signPairLoopRows n*(16*n+13))+n+5

private theorem sign_pair_loop_width_poly :
    PolyBounded (fun p : ThresholdModel=>(H p).length) signPairLoopWidth := by
  unfold signPairLoopWidth
  have names := (model_names_poly.comp (fst M I)).polyBounded_length
  have coeff := (binary_mul' (const 12) threshold_radius_poly).polyBounded_length
  exact (((PolyBounded.self.add names).add coeff).add (.const 1))

private theorem sign_pair_loop_budget_poly :
    PolyBounded (fun p : ThresholdModel=>(H p).length) signPairLoopBudget := by
  unfold signPairLoopBudget signPairLoopRows
  let w := sign_pair_loop_width_poly
  have rows := ((PolyBounded.const 2).mul w).add (w.mul (w.add (w.mul w)))
  exact ((((PolyBounded.const 6).mul (rows.mul (((PolyBounded.const 16).mul w).add (.const 13)))).add w).add (.const 5))

theorem sign_pair_iterate_encoded_bound (p : ThresholdModel) (i : Nat)
    (budget : i≤(modelNames p.1).length) :
    (H ((signPairAdvance^[i]) p)).length ≤ signPairLoopBudget p := by
  let q := (signPairAdvance^[i]) p
  let n := signPairLoopWidth p
  obtain ⟨env,coeff,support,rows⟩ := sign_pair_iterate_bounds p i
  have inputBits : (H p).length≤n := by unfold n signPairLoopWidth; omega
  have nameBits : (Ns (modelNames p.1)).length≤n := by unfold n signPairLoopWidth; omega
  have coefBits : (N (12*thresholdRadius p)).length≤n := by unfold n signPairLoopWidth; omega
  have names : (modelNames p.1).length≤n := (length_le_length_encList N _).trans nameBits
  have bits (v : Nat) (vm : v∈modelNames q.1) : (N v).length≤n :=
    (length_le_encList_of_mem N (support v vm)).trans nameBits
  have magnitude (z : Int) (hz : z.natAbs≤12*thresholdRadius p) : (I z).length≤n+1 := by
    have le := (length_encNat_mono hz).trans coefBits
    rw [length_encNat_eq_size] at le
    rw [length_encIntBin]
    omega
  have initialU : p.1.1.length≤n :=
    ((length_le_length_encList D _).trans ((length_le_encPair_left Ds Ws p.1).trans
      (length_le_encPair_left M I p))).trans inputBits
  have initialW : p.1.2.length≤n :=
    ((length_le_length_encList W _).trans ((length_le_encPair_right Ds Ws p.1).trans
      (length_le_encPair_left M I p))).trans inputBits
  have rowBound : modelRowCount q.1 ≤ signPairLoopRows n := by
    have init : modelRowCount p.1≤2*n := by unfold modelRowCount; omega
    have count := Nat.mul_le_mul (budget.trans names) (Nat.add_le_add names (Nat.mul_le_mul names names))
    change modelRowCount q.1≤_
    exact rows.trans ((Nat.add_le_add init count))
  have unarySize (d : Nat×Int) (mem : d∈q.1.1) : (D d).length≤8*n+6 := by
    have label := bits d.1 (model_name_iff.mpr (Or.inl ⟨d,mem,rfl⟩))
    have value := magnitude d.2 (coeff.1 d mem)
    rw [length_encPair]
    omega
  have bondSize (w : Coupling) (mem : w∈q.1.2) : (W w).length≤8*n+6 := by
    have left := bits w.1.1 (model_name_iff.mpr (Or.inr ⟨w,mem,Or.inl rfl⟩))
    have right := bits w.1.2 (model_name_iff.mpr (Or.inr ⟨w,mem,Or.inr rfl⟩))
    have value := magnitude w.2 (coeff.2 w mem)
    have key : ((encPair N N) w.1).length≤3*n+1 := by
      rw [length_encPair]
      omega
    change ((encPair (encPair N N) I) w).length≤_
    rw [length_encPair]
    omega
  have uCount : q.1.1.length ≤ signPairLoopRows n := by
    exact (Nat.le_add_right _ _).trans rowBound
  have wCount : q.1.2.length ≤ signPairLoopRows n := by
    exact (Nat.le_add_left _ _).trans rowBound
  have ubits : (Ds q.1.1).length ≤ signPairLoopRows n*(16*n+13) := by
    exact ((length_encList_le D q.1.1 unarySize).trans (Nat.mul_le_mul_right _ uCount)).trans_eq (by
      congr 1
      omega)
  have wbits : (Ws q.1.2).length ≤ signPairLoopRows n*(16*n+13) := by
    exact ((length_encList_le W q.1.2 bondSize).trans (Nat.mul_le_mul_right _ wCount)).trans_eq (by
      congr 1
      omega)
  have target := magnitude q.2 ((threshold_envelope_target env).trans (by omega))
  have modelBits : (M q.1).length≤3*(signPairLoopRows n*(16*n+13))+1 := by
    rw [length_encPair]
    omega
  change (H q).length≤6*(signPairLoopRows n*(16*n+13))+n+5
  rw [length_encPair]
  omega

theorem sign_pair_normalize_poly : ComputableInPolyTime signPairNormalize H H :=
  iterate ((length_list N).comp (model_names_poly.comp (fst M I))) id' sign_pair_advance_poly
    sign_pair_loop_budget_poly sign_pair_iterate_encoded_bound

theorem sign_pair_normalization_poly_exact :
    ∃ normalize : ThresholdModel→ThresholdModel,
      ComputableInPolyTime normalize H H ∧
      ∀ p,autoSignPairJoint (normalize p)=none ∧
        ((∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2)↔
          ∃ s : Nat→Int,Ternary s ∧ energy (normalize p).1 s<(normalize p).2) :=
  ⟨signPairNormalize,sign_pair_normalize_poly,fun p=>⟨sign_pair_normalize_terminal p,sign_pair_normalize_exact p⟩⟩

#print axioms sign_pair_iterate_encoded_bound
#print axioms sign_pair_normalize_poly
#print axioms sign_pair_normalization_poly_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
