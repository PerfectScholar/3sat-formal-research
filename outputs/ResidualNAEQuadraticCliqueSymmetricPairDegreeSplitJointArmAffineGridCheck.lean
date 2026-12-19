import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAffineGrid

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def affineGridSlope (rs : Ramps) (r F : Nat) : Int :=
  divideSigned (signedProfile rs (2*(r:Int)+(F:Int))-signedProfile rs (2*(r:Int))) F

def affineGridPoint (rs : Ramps) (r F : Nat) (B : Int) (q : Nat) : Bool :=
  let p := 2*(r:Int)*(q:Int)
  let v := signedProfile rs p
  let d := B*(q:Int)*(F:Int)
  (signedProfile rs (p-(F:Int)) == v-d) && (signedProfile rs (p+(F:Int)) == v+d)

def affineGridRangeCheck (rs : Ramps) (r n F : Nat) (B : Int) : Bool :=
  decide (n≤rs.length) &&
    (List.range (min n rs.length+1)).all (affineGridPoint rs r F B)

theorem affine_grid_range_sound {rs : Ramps} {r n F : Nat} {B : Int}
    (passed : affineGridRangeCheck rs r n F B=true) : AffineGridFit rs r n F B := by
  apply (affine_grid_endpoints_iff rs r n F B).mp
  intro q cq
  change (decide (n≤rs.length) &&
    (List.range (min n rs.length+1)).all (affineGridPoint rs r F B))=true at passed
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at passed
  have hit := passed.2 q.natAbs (by rw [min_eq_left passed.1,List.mem_range]; omega)
  unfold affineGridPoint at hit
  simp only [Bool.and_eq_true,beq_iff_eq] at hit
  by_cases pos : 0≤q
  · simpa only [Int.ofNat_natAbs_of_nonneg pos] using hit
  · have cast : (q.natAbs:Int)=-q := by
      rw [Int.natCast_natAbs,abs_of_nonpos (by omega)]
    rw [cast] at hit
    have eq1 : 2*(r:Int)*(-q)-(F:Int)= -(2*(r:Int)*q+(F:Int)) := by ring
    have eq2 : 2*(r:Int)*(-q)+(F:Int)= -(2*(r:Int)*q-(F:Int)) := by ring
    have eq3 : 2*(r:Int)*(-q)= -(2*(r:Int)*q) := by ring
    rw [eq1,eq2,eq3,signed_profile_even,signed_profile_even,signed_profile_even] at hit
    obtain ⟨lo,hi⟩ := hit
    constructor <;> linarith only [lo,hi]

def affineGridRadiusCheck (rs : Ramps) (bs : Charges) (r : Nat) : Bool :=
  let rows := splitGrid r bs
  let n := baseRadius (gridCoarse rows)
  let F := baseRadius (gridFine rows)
  let cap := 2*(min n rs.length)+1
  decide (0<r) && decide (0<n) && affineGridRangeCheck rs r n F (affineGridSlope rs r F) &&
    packedChainCheck rs cap (scaledGrid r rows)

theorem affine_grid_radius_sound {rs : Ramps} {bs : Charges} {r : Nat}
    (unique : (bs.map Prod.fst).Nodup) (passed : affineGridRadiusCheck rs bs r=true) : SampleFits rs bs := by
  let rows := splitGrid r bs
  let n := baseRadius (gridCoarse rows)
  let F := baseRadius (gridFine rows)
  change (decide (0<r) && decide (0<n) && affineGridRangeCheck rs r n F (affineGridSlope rs r F) &&
    packedChainCheck rs (2*(min n rs.length)+1) (scaledGrid r rows))=true at passed
  simp only [Bool.and_eq_true,decide_eq_true_eq] at passed
  have sep : ((scaledGrid r rows).map Prod.fst).Nodup := by
    have eq : (scaledGrid r rows).map Prod.fst=(gridJoined r rows).map Prod.fst := by
      simp [scaledGrid,gridJoined,scaleGridRow,joinGridRow,List.map_map,Function.comp_def]
    rwa [eq,split_grid_join]
  have small := packed_chain_sound sep passed.2
  have line := affine_grid_range_sound passed.1.2
  have exact := (affine_grid_fit_iff line rows le_rfl le_rfl).mpr small
  rwa [split_grid_join] at exact

def affineRadii (rs : Ramps) : List Nat :=
  rs.flatMap fun a => rs.map fun b => (a.1+b.1)/2

def affineGridSearch (rs : Ramps) (bs : Charges) : Bool :=
  (affineRadii rs).any (affineGridRadiusCheck rs bs)

theorem affine_grid_search_sound {rs : Ramps} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (passed : affineGridSearch rs bs=true) : SampleFits rs bs := by
  obtain ⟨r,_,h⟩ := List.any_eq_true.mp passed
  exact affine_grid_radius_sound unique h

theorem affine_grid_noncentered_control :
    let rs : Ramps := [(9,1),(11,1),(29,1),(31,1),(49,1),(51,1)]
    let bs : Charges := [(1,20),(2,20),(3,21)]
    centeredSearch rs bs=false ∧ affineGridRadiusCheck rs bs 10=true ∧ affineGridSearch rs bs=true := by
  decide

#print axioms affine_grid_range_sound
#print axioms affine_grid_radius_sound
#print axioms affine_grid_search_sound
#print axioms affine_grid_noncentered_control

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

