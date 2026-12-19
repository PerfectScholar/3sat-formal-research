import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPerturbationPatch
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroGapWindow

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def roundMagnitudeRow (center : Nat) (d : Nat×Int) : GridRow :=
  let anchor := alignedUnit d.2*(center:Int)
  (d.1,anchor,d.2-anchor)

theorem round_magnitude_actual (c : Nat) (d : Nat×Int) :
    perturbRow (roundMagnitudeRow c d)=d := by
  apply Prod.ext
  · rfl
  · simp [perturbRow,roundMagnitudeRow]

theorem round_magnitude_delta (c : Nat) (d : Nat×Int) :
    (roundMagnitudeRow c d).2.2.natAbs=((d.2.natAbs:Int)-(c:Int)).natAbs := by
  unfold roundMagnitudeRow
  by_cases pos : 0≤d.2
  · have eq : (d.2.natAbs:Int)=d.2 := by omega
    simp [alignedUnit,pos,eq]
  · have eq : (d.2.natAbs:Int)= -d.2 := by omega
    simp only [alignedUnit,pos,ite_false,neg_mul,one_mul,eq]
    rw [show d.2- -(c:Int)= -(-d.2-(c:Int)) by ring,Int.natAbs_neg]

def pairClamp (center : Nat) (p : GapPair) : Nat :=
  min (max center (min p.1.2.natAbs p.2.2.natAbs)) (max p.1.2.natAbs p.2.2.natAbs)

theorem pair_clamp_bounds (center : Nat) (p : GapPair) :
    min p.1.2.natAbs p.2.2.natAbs≤pairClamp center p ∧
      pairClamp center p≤max p.1.2.natAbs p.2.2.natAbs := by
  unfold pairClamp
  exact ⟨le_min (le_max_right _ _) (min_le_max),min_le_right _ _⟩

def pairRoundedGrid (center : Nat) (p : GapPair) : GridRows :=
  [roundMagnitudeRow (pairClamp center p) p.1,roundMagnitudeRow (pairClamp center p) p.2]

theorem pair_rounded_radius (center : Nat) (p : GapPair) :
    baseRadius (gridFine (pairRoundedGrid center p))=pairGap p := by
  let c := pairClamp center p
  have bounds := pair_clamp_bounds center p
  change min p.1.2.natAbs p.2.2.natAbs≤c ∧ c≤max p.1.2.natAbs p.2.2.natAbs at bounds
  change (roundMagnitudeRow c p.1).2.2.natAbs+( (roundMagnitudeRow c p.2).2.2.natAbs+0)=pairGap p
  rw [round_magnitude_delta,round_magnitude_delta]
  unfold pairGap
  by_cases order : p.1.2.natAbs≤p.2.2.natAbs
  · rw [min_eq_left order,max_eq_right order] at bounds
    omega
  · have rev : p.2.2.natAbs≤p.1.2.natAbs := by omega
    rw [min_eq_right rev,max_eq_left rev] at bounds
    omega

def matchingRoundedGrid (center : Nat) (ps : List GapPair) : GridRows :=
  ps.flatMap (pairRoundedGrid center)

theorem matching_rounded_actual (center : Nat) (ps : List GapPair) :
    perturbedRows (matchingRoundedGrid center ps)=matchingRows ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change perturbRow (roundMagnitudeRow (pairClamp center p) p.1)::
      perturbRow (roundMagnitudeRow (pairClamp center p) p.2)::perturbedRows (matchingRoundedGrid center ps)=
      p.1::p.2::matchingRows ps
    rw [round_magnitude_actual,round_magnitude_actual,ih]

theorem matching_rounded_radius (center : Nat) (ps : List GapPair) :
    baseRadius (gridFine (matchingRoundedGrid center ps))=matchingGapRadius ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (roundMagnitudeRow (pairClamp center p) p.1).2.2.natAbs+
      ((roundMagnitudeRow (pairClamp center p) p.2).2.2.natAbs+
        baseRadius (gridFine (matchingRoundedGrid center ps)))=
      pairGap p+matchingGapRadius ps
    have pair := pair_rounded_radius center p
    change (roundMagnitudeRow (pairClamp center p) p.1).2.2.natAbs+
      ((roundMagnitudeRow (pairClamp center p) p.2).2.2.natAbs+0)=pairGap p at pair
    rw [ih]
    omega

def unpairedRows (bs : Charges) (ps : List GapPair) : Charges :=
  bs.filter fun d=>!(matchingRows ps).contains d

def unchangedGrid (bs : Charges) : GridRows := bs.map fun d=>(d.1,d.2,0)

theorem unchanged_grid_actual (bs : Charges) : perturbedRows (unchangedGrid bs)=bs := by
  simp [perturbedRows,unchangedGrid,perturbRow,List.map_map,Function.comp_def]

theorem unchanged_grid_radius (bs : Charges) : baseRadius (gridFine (unchangedGrid bs))=0 := by
  simp [baseRadius,gridFine,unchangedGrid,List.map_map,Function.comp_def]

def matchingRoundRows (bs : Charges) (ps : List GapPair) (center : Nat) : GridRows :=
  matchingRoundedGrid center ps++unchangedGrid (unpairedRows bs ps)

theorem matching_round_actual (bs : Charges) (ps : List GapPair) (center : Nat) :
    perturbedRows (matchingRoundRows bs ps center)=matchingRows ps++unpairedRows bs ps := by
  unfold matchingRoundRows perturbedRows
  rw [List.map_append]
  exact congrArg₂ List.append (matching_rounded_actual center ps) (unchanged_grid_actual _)

theorem matching_round_residual_radius (bs : Charges) (ps : List GapPair) (center : Nat) :
    baseRadius (gridFine (matchingRoundRows bs ps center))=matchingGapRadius ps := by
  have eq : baseRadius (gridFine (matchingRoundRows bs ps center))=
      baseRadius (gridFine (matchingRoundedGrid center ps))+
        baseRadius (gridFine (unchangedGrid (unpairedRows bs ps))) := by
    simp [matchingRoundRows,gridFine,baseRadius,List.map_append,List.sum_append]
  rw [eq,matching_rounded_radius,unchanged_grid_radius,add_zero]

theorem matching_round_perm {bs : Charges} {ps : List GapPair} (center : Nat)
    (unique : (bs.map Prod.fst).Nodup) (valid : gapMatchingValid bs ps=true) :
    (perturbedRows (matchingRoundRows bs ps center)).Perm bs := by
  have hs := valid
  simp only [gapMatchingValid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at hs
  have nd := List.Nodup.of_map Prod.fst unique
  have distinct := List.Nodup.of_map Prod.fst hs.1
  have picked : (bs.filter (matchingRows ps).contains).Perm (matchingRows ps) := by
    apply (List.perm_ext_iff_of_nodup (nd.filter _) distinct).mpr
    intro e
    simp only [List.mem_filter,List.contains_iff_mem,and_iff_right_iff_imp]
    exact hs.2 e
  rw [matching_round_actual]
  exact (picked.append_right _).symm.trans (List.filter_append_perm _ _)

theorem matching_round_labels {bs : Charges} {ps : List GapPair} (center : Nat)
    (unique : (bs.map Prod.fst).Nodup) (valid : gapMatchingValid bs ps=true) :
    ((matchingRoundRows bs ps center).map Prod.fst).Nodup := by
  have perm := (matching_round_perm center unique valid).map Prod.fst
  rw [(perturb_labels (matchingRoundRows bs ps center)).2.2] at perm
  exact perm.nodup_iff.mpr unique

theorem zero_gap_round_radius_necessary {rs : Ramps} {bs : Charges} {ps : List GapPair}
    (fit : SampleFits rs bs) (unique : (bs.map Prod.fst).Nodup)
    (valid : gapMatchingValid bs ps=true)
    (zero : ∀ p∈ps,signedProfile rs (pairGap p:Int)=0) (center : Nat) :
    signedProfile rs (baseRadius (gridFine (matchingRoundRows bs ps center)):Int)=0 := by
  have hs := valid
  simp only [gapMatchingValid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at hs
  rw [matching_round_residual_radius]
  exact matching_zero_gap_radius fit unique ps hs.1 hs.2 zero

#print axioms pair_rounded_radius
#print axioms matching_round_residual_radius
#print axioms matching_round_perm
#print axioms zero_gap_round_radius_necessary

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
