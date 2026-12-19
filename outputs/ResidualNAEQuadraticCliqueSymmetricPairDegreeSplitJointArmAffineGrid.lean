import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCenteredModel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def AffineGridFit (rs : Ramps) (r n F : Nat) (B : Int) : Prop :=
  ∀ q s : Int, q.natAbs≤n → s.natAbs≤F →
    signedProfile rs (2*(r:Int)*q+s)=signedProfile rs (2*(r:Int)*q)+B*q*s

def AffineGridEndpoints (rs : Ramps) (r n F : Nat) (B : Int) : Prop :=
  ∀ q : Int, q.natAbs≤n →
    signedProfile rs (2*(r:Int)*q-(F:Int))=signedProfile rs (2*(r:Int)*q)-B*q*(F:Int) ∧
    signedProfile rs (2*(r:Int)*q+(F:Int))=signedProfile rs (2*(r:Int)*q)+B*q*(F:Int)

theorem affine_grid_endpoints_iff (rs : Ramps) (r n F : Nat) (B : Int) :
    AffineGridEndpoints rs r n F B ↔ AffineGridFit rs r n F B := by
  constructor
  · intro endpts q s cq cs
    by_cases zero : F=0
    · have z : s=0 := by omega
      simp [z]
    · have pos : (F:Int)>0 := by omega
      have bounds : -(F:Int) ≤ s ∧ s ≤ (F:Int) := by
        rw [← abs_le,← Int.natCast_natAbs]
        exact_mod_cast cs
      obtain ⟨lower,upper⟩ := endpts q cq
      have mid : signedProfile rs (2*(r:Int)*q-(F:Int)) +
          signedProfile rs (2*(r:Int)*q+(F:Int))=2*signedProfile rs (2*(r:Int)*q) := by
        rw [lower,upper]
        ring
      have line := midpoint_linear rs (2*(r:Int)*q) (F:Int) s bounds.1 bounds.2 mid
      rw [upper] at line
      apply mul_left_cancel₀ (ne_of_gt pos)
      linear_combination line
  · intro fit q cq
    have lo := fit q (-(F:Int)) cq (by simp)
    have hi := fit q (F:Int) cq (by simp)
    exact ⟨by simpa [sub_eq_add_neg] using lo,hi⟩

def scaleGridRow (r : Nat) (d : GridRow) : Nat × Int := (d.1,2*(r:Int)*d.2.1)
def scaledGrid (r : Nat) (rows : GridRows) : Charges := rows.map (scaleGridRow r)

theorem scaled_grid_field (r : Nat) (rows : GridRows) (s : Nat → Int) :
    fieldRows (scaledGrid r rows) s=2*(r:Int)*fieldRows (gridCoarse rows) s := by
  induction rows with
  | nil => simp [scaledGrid,gridCoarse,fieldRows]
  | cons d rows ih =>
    simp only [scaledGrid,gridCoarse,fieldRows,scaleGridRow,List.map_cons,List.sum_cons] at ih ⊢
    linarith only [ih]

theorem affine_grid_patch {rs : Ramps} {r n F : Nat} {B : Int} (fit : AffineGridFit rs r n F B)
    (rows : GridRows) (coarse : baseRadius (gridCoarse rows)≤n)
    (fine : baseRadius (gridFine rows)≤F) (s : Nat → Int) :
    energy (sampledPatch rs (gridJoined r rows)) s =
      energy (sampledPatch rs (scaledGrid r rows)) s+
      B*fieldRows (gridCoarse rows) s*fieldRows (gridFine rows) s := by
  induction rows with
  | nil => simp [gridJoined,scaledGrid,gridCoarse,gridFine,sampledPatch,energy,fieldRows,
      CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.pairs,CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails]
  | cons d rows ih =>
    have rc : baseRadius (gridCoarse (d::rows))=d.2.1.natAbs+baseRadius (gridCoarse rows) := rfl
    have rf : baseRadius (gridFine (d::rows))=d.2.2.natAbs+baseRadius (gridFine rows) := rfl
    have dc : d.2.1.natAbs≤n := by omega
    have df : d.2.2.natAbs≤F := by omega
    have tailC : baseRadius (gridCoarse rows)≤n := by omega
    have tailF : baseRadius (gridFine rows)≤F := by omega
    have head := fit d.2.1 d.2.2 dc df
    have each (e : GridRow) (he : e ∈ rows) :
        patchPairValue rs (joinGridRow r d).2 (joinGridRow r e).2 =
          patchPairValue rs (scaleGridRow r d).2 (scaleGridRow r e).2+
          B*(d.2.1*e.2.2+e.2.1*d.2.2) := by
      have ec := row_weight_bound (gridCoarse rows) (List.mem_map_of_mem he :
        (e.1,e.2.1) ∈ gridCoarse rows)
      have ef := row_weight_bound (gridFine rows) (List.mem_map_of_mem he :
        (e.1,e.2.2) ∈ gridFine rows)
      change e.2.1.natAbs ≤ baseRadius (gridCoarse rows) at ec
      change e.2.2.natAbs ≤ baseRadius (gridFine rows) at ef
      have ec' : e.2.1.natAbs≤n := by omega
      have ef' : e.2.2.natAbs≤F := by omega
      have sumC : (d.2.1+e.2.1).natAbs≤n := by
        have tri := Int.natAbs_add_le d.2.1 e.2.1
        omega
      have sumF : (d.2.2+e.2.2).natAbs≤F := by
        have tri := Int.natAbs_add_le d.2.2 e.2.2
        omega
      have other := fit e.2.1 e.2.2 ec' ef'
      have both := fit (d.2.1+e.2.1) (d.2.2+e.2.2) sumC sumF
      unfold patchPairValue joinGridRow scaleGridRow
      rw [show 2*(r:Int)*d.2.1+d.2.2+(2*(r:Int)*e.2.1+e.2.2)=
        2*(r:Int)*(d.2.1+e.2.1)+(d.2.2+e.2.2) by ring,both,head,other,
        show 2*(r:Int)*(d.2.1+e.2.1)=2*(r:Int)*d.2.1+2*(r:Int)*e.2.1 by ring]
      ring
    have crossSum (es : GridRows) (sub : ∀ e ∈ es, e ∈ rows) :
        patchCrossCost rs (joinGridRow r d) (gridJoined r es) s =
          patchCrossCost rs (scaleGridRow r d) (scaledGrid r es) s+
          B*s d.1*(d.2.2*fieldRows (gridCoarse es) s+d.2.1*fieldRows (gridFine es) s) := by
      induction es with
      | nil => simp [gridJoined,scaledGrid,gridCoarse,gridFine,fieldRows,patchCrossCost]
      | cons e es ih' =>
        have h := each e (sub e List.mem_cons_self)
        have rest := ih' (fun a ha => sub a (List.mem_cons_of_mem _ ha))
        change patchCrossCost rs (joinGridRow r d) (joinGridRow r e::gridJoined r es) s=
          patchCrossCost rs (scaleGridRow r d) (scaleGridRow r e::scaledGrid r es) s+_
        simp only [patchCrossCost,List.map_cons,List.sum_cons,gridCoarse,gridFine,fieldRows,
          joinGridRow,scaleGridRow] at rest h ⊢
        rw [h,rest]
        ring
    have cross := crossSum rows (fun _ h => h)
    have rest := ih tailC tailF
    change energy (sampledPatch rs (joinGridRow r d::gridJoined r rows)) s=
      energy (sampledPatch rs (scaleGridRow r d::scaledGrid r rows)) s+_
    rw [sampled_patch_cons,sampled_patch_cons,cross,rest]
    simp only [joinGridRow,scaleGridRow,gridCoarse,gridFine,fieldRows,List.map_cons,List.sum_cons]
    rw [head]
    ring

theorem affine_grid_fit_iff {rs : Ramps} {r n F : Nat} {B : Int}
    (fit : AffineGridFit rs r n F B) (rows : GridRows)
    (coarse : baseRadius (gridCoarse rows)≤n) (fine : baseRadius (gridFine rows)≤F) :
    SampleFits rs (gridJoined r rows) ↔ SampleFits rs (scaledGrid r rows) := by
  have correction (s : Nat → Int) (valid : Ternary s) :
      signedProfile rs (fieldRows (gridJoined r rows) s) =
        signedProfile rs (fieldRows (scaledGrid r rows) s)+
          B*fieldRows (gridCoarse rows) s*fieldRows (gridFine rows) s := by
    rw [grid_fields,scaled_grid_field]
    exact fit _ _ ((field_radius _ s valid).trans coarse) ((field_radius _ s valid).trans fine)
  constructor
  · intro h s valid
    have e := h s valid
    rw [affine_grid_patch fit rows coarse fine s,correction s valid] at e
    omega
  · intro h s valid
    rw [affine_grid_patch fit rows coarse fine s,correction s valid,h s valid]

#print axioms affine_grid_endpoints_iff
#print axioms affine_grid_patch
#print axioms affine_grid_fit_iff

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

