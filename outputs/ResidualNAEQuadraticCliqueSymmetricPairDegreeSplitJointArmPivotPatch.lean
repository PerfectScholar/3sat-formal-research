import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPivotProfileNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmReachableModelNative
import ResidualAffineCoverMultiplicity

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective

set_option maxHeartbeats 3500000

def patchPairValue (rs : Ramps) (a b : Int) : Int :=
  signedProfile rs (a+b)-signedProfile rs a-signedProfile rs b

def patchCharge (rs : Ramps) (d : Nat × Int) : Nat × Int :=
  (d.1,signedProfile rs d.2)

def patchBond (rs : Ramps) (d : (Nat × Int) × (Nat × Int)) : Coupling :=
  ((d.1.1,d.2.1),patchPairValue rs d.1.2 d.2.2)

def sampledPatch (rs : Ramps) (bs : Charges) : Model :=
  (bs.map (patchCharge rs),(CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.pairs bs).map (patchBond rs))

def patchCrossCost (rs : Ramps) (d : Nat × Int) (bs : Charges) (s : Nat → Int) : Int :=
  (bs.map fun e => patchPairValue rs d.2 e.2*s d.1*s e.1).sum

theorem sampled_patch_cons (rs : Ramps) (d : Nat × Int) (bs : Charges) (s : Nat → Int) :
    energy (sampledPatch rs (d::bs)) s =
      signedProfile rs d.2*(s d.1)^2+patchCrossCost rs d bs s+energy (sampledPatch rs bs) s := by
  simp only [sampledPatch,CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.pairs_cons,
    energy,List.map_cons,List.sum_cons,List.map_append,List.sum_append,List.map_map,
    Function.comp_def,patchCharge,patchBond,unary,bond,patchCrossCost]
  ring

theorem patch_cross_sum (rs : Ramps) (d : Nat × Int) (bs : Charges) (s : Nat → Int) (den factor : Int)
    (each : ∀ e ∈ bs, den*patchPairValue rs d.2 e.2=factor*e.2) :
    den*patchCrossCost rs d bs s=factor*s d.1*fieldRows bs s := by
  induction bs with
  | nil => simp [patchCrossCost,fieldRows]
  | cons e bs ih =>
    have head := each e List.mem_cons_self
    have rest := ih (fun f hf => each f (List.mem_cons_of_mem _ hf))
    simp only [patchCrossCost,fieldRows,List.map_cons,List.sum_cons] at rest ⊢
    linear_combination (s d.1*s e.1)*head+rest

theorem from_tail_values (w : Int) (ws : List Int) {h : Int} (mem : h ∈ fieldValues ws) :
    h ∈ fieldValues (w::ws) :=
  (extend_values_mem w (fieldValues ws) h).mpr ⟨h,mem,Or.inl rfl⟩

theorem head_plus_tail_value (w : Int) (ws : List Int) {h : Int} (mem : h ∈ fieldValues ws) :
    w+h ∈ fieldValues (w::ws) :=
  (extend_values_mem w (fieldValues ws) (w+h)).mpr ⟨h,mem,Or.inr (Or.inl (by ring))⟩

theorem scaled_rest_patch (rs : Ramps) (bs : Charges) (den a : Int)
    (fit : ∀ h ∈ fieldValues (bs.map Prod.snd), den*signedProfile rs h=a*h^2) (s : Nat → Int) :
    den*energy (sampledPatch rs bs) s=a*(fieldRows bs s)^2 := by
  induction bs with
  | nil => simp [sampledPatch,CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.pairs,
      CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails,energy,fieldRows]
  | cons d bs ih =>
    have restFit : ∀ h ∈ fieldValues (bs.map Prod.snd), den*signedProfile rs h=a*h^2 :=
      fun h hh => fit h (from_tail_values d.2 _ hh)
    have head := fit d.2 (weight_in_field_values (List.mem_map_of_mem List.mem_cons_self))
    have crossEach : ∀ e ∈ bs, den*patchPairValue rs d.2 e.2=(2*a*d.2)*e.2 := by
      intro e he
      have single := restFit e.2 (weight_in_field_values (List.mem_map_of_mem he))
      have both := fit (d.2+e.2) (head_plus_tail_value d.2 _ (weight_in_field_values (List.mem_map_of_mem he)))
      unfold patchPairValue
      linarith only [head,single,both]
    have cross := patch_cross_sum rs d bs s den (2*a*d.2) crossEach
    have rest := ih restFit
    rw [sampled_patch_cons]
    simp only [fieldRows,List.map_cons,List.sum_cons] at cross rest ⊢
    linear_combination (s d.1)^2*head+cross+rest

theorem pivot_sample_patch (rs : Ramps) (d : Nat × Int) (bs : Charges)
    (fit : PivotFits rs d.2 (bs.map Prod.snd)) (s : Nat → Int) (valid : Ternary s) :
    energy (sampledPatch rs (d::bs)) s=signedProfile rs (fieldRows (d::bs) s) := by
  let ws := bs.map Prod.snd
  let den := pivotScale ws
  let a := pivotBase rs ws
  let b := pivotCross rs d.2 ws
  let c := pivotDiag rs d.2 ws
  have restFit : ∀ h ∈ fieldValues ws, den*signedProfile rs h=a*h^2 := by
    intro h hh
    have eq := fit h hh 0 (by simp [SpinValue])
    simp [pivotQuad,den,a] at eq ⊢
    exact eq
  have head : den*signedProfile rs d.2=c := rfl
  have crossEach : ∀ e ∈ bs, den*patchPairValue rs d.2 e.2=b*e.2 := by
    intro e he
    have listed := weight_in_field_values (List.mem_map_of_mem he : e.2 ∈ ws)
    have single := restFit e.2 listed
    have mixed := fit e.2 listed 1 (by simp [SpinValue])
    simp only [mul_one,pivotQuad,one_pow] at mixed
    change den*signedProfile rs (d.2+e.2)=a*e.2^2+b*e.2+c at mixed
    unfold patchPairValue
    linarith only [mixed,single,head]
  have cross := patch_cross_sum rs d bs s den b crossEach
  have rest := scaled_rest_patch rs bs den a restFit s
  have eq : den*signedProfile rs (d.2*s d.1+fieldRows bs s) =
      a*(fieldRows bs s)^2+b*s d.1*fieldRows bs s+c*(s d.1)^2 :=
    fit (fieldRows bs s) (actual_field_values bs s valid) (s d.1) (valid d.1)
  have total : den*energy (sampledPatch rs (d::bs)) s =
      den*signedProfile rs (fieldRows (d::bs) s) := by
    rw [sampled_patch_cons]
    simp only [fieldRows,List.map_cons,List.sum_cons] at cross rest eq ⊢
    linarith only [head,cross,rest,eq,show den*signedProfile rs d.2*(s d.1)^2=c*(s d.1)^2
      by rw [head]]
  exact mul_left_cancel₀ (ne_of_gt (pivot_scale_positive ws)) total

#print axioms scaled_rest_patch
#print axioms pivot_sample_patch

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

