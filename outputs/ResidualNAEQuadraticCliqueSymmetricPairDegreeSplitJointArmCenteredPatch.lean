import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCenteredProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective

set_option maxHeartbeats 3500000

abbrev GridRow := Nat × (Int × Int)
abbrev GridRows := List GridRow

def gridCoarse (rows : GridRows) : Charges := rows.map fun d => (d.1,d.2.1)
def gridFine (rows : GridRows) : Charges := rows.map fun d => (d.1,d.2.2)
def joinGridRow (r : Nat) (d : GridRow) : Nat × Int := (d.1,2*(r:Int)*d.2.1+d.2.2)
def gridJoined (r : Nat) (rows : GridRows) : Charges := rows.map (joinGridRow r)

def CenteredFit (rs : Ramps) (r n K : Nat) : Prop :=
  ∀ q s : Int, q.natAbs≤n → s.natAbs≤r →
    signedProfile rs (2*(r:Int)*q+s)= -(K:Int)*((r:Int)*q^2+q*s)

theorem grid_centered_fit (r n : Nat) (positive : 0<r) :
    CenteredFit (centeredRamps r n) r n 1 := by
  intro q s cq cs
  have c : |s|≤(r:Int) := by rw [← Int.natCast_natAbs]; exact_mod_cast cs
  rw [abs_le] at c
  have eq := centered_profile_exact r n q s positive cq c.1 c.2
  rw [eq]
  push_cast
  ring

theorem grid_fields (r : Nat) (rows : GridRows) (s : Nat → Int) :
    fieldRows (gridJoined r rows) s=2*(r:Int)*fieldRows (gridCoarse rows) s+fieldRows (gridFine rows) s := by
  induction rows with
  | nil => simp [gridJoined,gridCoarse,gridFine,fieldRows]
  | cons d rows ih =>
    simp only [gridJoined,gridCoarse,gridFine,fieldRows,joinGridRow,List.map_cons,List.sum_cons] at ih ⊢
    linarith only [ih]

theorem grid_patch_energy {rs : Ramps} {r n K : Nat} (fit : CenteredFit rs r n K) (rows : GridRows)
    (coarse : baseRadius (gridCoarse rows)≤n) (fine : baseRadius (gridFine rows)≤r) (s : Nat → Int) :
    energy (sampledPatch rs (gridJoined r rows)) s =
      -(K:Int)*((r:Int)*(fieldRows (gridCoarse rows) s)^2+
        fieldRows (gridCoarse rows) s*fieldRows (gridFine rows) s) := by
  induction rows with
  | nil => simp [gridJoined,gridCoarse,gridFine,sampledPatch,energy,fieldRows,
      CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.pairs,CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails]
  | cons d rows ih =>
    have rc : baseRadius (gridCoarse (d::rows))=d.2.1.natAbs+baseRadius (gridCoarse rows) := rfl
    have rf : baseRadius (gridFine (d::rows))=d.2.2.natAbs+baseRadius (gridFine rows) := rfl
    have dc : d.2.1.natAbs≤n := by omega
    have df : d.2.2.natAbs≤r := by omega
    have tailC : baseRadius (gridCoarse rows)≤n := by omega
    have tailF : baseRadius (gridFine rows)≤r := by omega
    have head := fit d.2.1 d.2.2 dc df
    have each (e : GridRow) (he : e ∈ rows) :
        patchPairValue rs (joinGridRow r d).2 (joinGridRow r e).2 =
          -(K:Int)*(2*(r:Int)*d.2.1*e.2.1+d.2.1*e.2.2+e.2.1*d.2.2) := by
      have ec := row_weight_bound (gridCoarse rows) (List.mem_map_of_mem he :
        (e.1,e.2.1) ∈ gridCoarse rows)
      have ef := row_weight_bound (gridFine rows) (List.mem_map_of_mem he :
        (e.1,e.2.2) ∈ gridFine rows)
      change e.2.1.natAbs ≤ baseRadius (gridCoarse rows) at ec
      change e.2.2.natAbs ≤ baseRadius (gridFine rows) at ef
      have ec' : e.2.1.natAbs≤n := by omega
      have ef' : e.2.2.natAbs≤r := by omega
      have sumC : (d.2.1+e.2.1).natAbs≤n := by
        have tri := Int.natAbs_add_le d.2.1 e.2.1
        omega
      have sumF : (d.2.2+e.2.2).natAbs≤r := by
        have tri := Int.natAbs_add_le d.2.2 e.2.2
        omega
      have other := fit e.2.1 e.2.2 ec' ef'
      have both := fit (d.2.1+e.2.1) (d.2.2+e.2.2) sumC sumF
      unfold patchPairValue joinGridRow
      rw [show 2*(r:Int)*d.2.1+d.2.2+(2*(r:Int)*e.2.1+e.2.2)=
        2*(r:Int)*(d.2.1+e.2.1)+(d.2.2+e.2.2) by ring,both,head,other]
      ring
    have crossSum (es : GridRows) (sub : ∀ e ∈ es, e ∈ rows) :
        patchCrossCost rs (joinGridRow r d) (gridJoined r es) s =
          -(K:Int)*(s d.1)*((2*(r:Int)*d.2.1+d.2.2)*fieldRows (gridCoarse es) s+
            d.2.1*fieldRows (gridFine es) s) := by
      induction es with
      | nil => simp [gridJoined,gridCoarse,gridFine,fieldRows,patchCrossCost]
      | cons e es ih' =>
        have h := each e (sub e List.mem_cons_self)
        have rest := ih' (fun a ha => sub a (List.mem_cons_of_mem _ ha))
        change patchCrossCost rs (joinGridRow r d) (joinGridRow r e::gridJoined r es) s=_ 
        simp only [patchCrossCost,List.map_cons,List.sum_cons,gridCoarse,gridFine,fieldRows,joinGridRow] at rest h ⊢
        rw [h,rest]
        ring
    have cross := crossSum rows (fun _ h => h)
    have rest := ih tailC tailF
    change energy (sampledPatch rs (joinGridRow r d::gridJoined r rows)) s=_
    rw [sampled_patch_cons,cross,rest]
    simp only [joinGridRow,gridCoarse,gridFine,fieldRows,List.map_cons,List.sum_cons]
    rw [head]
    ring

theorem centered_grid_sample_fit {rs : Ramps} {r n K : Nat} (fit : CenteredFit rs r n K) (rows : GridRows)
    (coarse : baseRadius (gridCoarse rows)≤n) (fine : baseRadius (gridFine rows)≤r) :
    SampleFits rs (gridJoined r rows) := by
  intro s valid
  rw [grid_patch_energy fit rows coarse fine s,grid_fields]
  have cq := (field_radius (gridCoarse rows) s valid).trans coarse
  have fq := (field_radius (gridFine rows) s valid).trans fine
  rw [fit _ _ cq fq]

#print axioms grid_centered_fit
#print axioms grid_patch_energy
#print axioms centered_grid_sample_fit

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

