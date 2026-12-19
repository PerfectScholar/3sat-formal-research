import ResidualConditionalHornGroupedAffineQuotientRecursionPure
import ResidualConditionalHornGroupedAffineQuotientResidualMassControls
import ResidualPureSweepBarrier

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.PurePreprocess.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PureSweep (sweep keep occurs occurs_iff BothSigns)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts)
open ResidualMass (wire cube link linked)

set_option maxRecDepth 35000
set_option maxHeartbeats 9500000

private theorem wire_sign (j : Nat) (p : Fin 3) (b : Bool) :
    ∃ r ∈ cube j, (wire j p,b) ∈ r := by
  let positive : Row := [(wire j 0,true),(wire j 1,true),(wire j 2,true)]
  let negative : Row := [(wire j 0,false),(wire j 1,false),(wire j 2,true)]
  let mixed : Row := [(wire j 0,true),(wire j 1,false),(wire j 2,false)]
  have hp : positive ∈ cube j := by simp [positive,cube,AffineCertificate.rows]
  have hn : negative ∈ cube j := by simp [negative,cube,AffineCertificate.rows]
  have hm : mixed ∈ cube j := by simp [mixed,cube,AffineCertificate.rows]
  fin_cases p <;> cases b
  · exact ⟨negative,hn,by simp [negative]⟩
  · exact ⟨positive,hp,by simp [positive]⟩
  · exact ⟨negative,hn,by simp [negative]⟩
  · exact ⟨positive,hp,by simp [positive]⟩
  · exact ⟨mixed,hm,by simp [mixed]⟩
  · exact ⟨positive,hp,by simp [positive]⟩

private theorem cubes_both (names : List Nat) : BothSigns (names.flatMap cube) := by
  intro v seen b
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp seen
  obtain ⟨j,hj,used⟩ := List.mem_flatMap.mp hr
  obtain ⟨p,eq⟩ := ResidualMass.cube_name used hl
  change v = wire j p at eq
  subst v
  obtain ⟨q,hq,lit⟩ := wire_sign j p b
  exact ⟨q,List.mem_flatMap.mpr ⟨j,hj,hq⟩,lit⟩

theorem linked_sweep (names : List Nat) : sweep (linked names) = names.flatMap cube := by
  have noNeg : occurs (linked names) (0,false) = false := by
    apply Bool.eq_false_iff.mpr
    intro witnessed
    obtain ⟨r,hr,hl⟩ := (occurs_iff ..).mp witnessed
    rcases List.mem_append.mp hr with wide | tie
    · obtain ⟨j,_,used⟩ := List.mem_flatMap.mp wide
      obtain ⟨p,eq⟩ := ResidualMass.cube_name used hl
      change 0 = wire j p at eq
      unfold wire at eq
      omega
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp tie
      simp [link] at hl
  have keepCubes : (names.flatMap cube).filter (keep (linked names)) = names.flatMap cube := by
    apply List.filter_eq_self.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro l hl
    obtain ⟨q,hq,opposite⟩ := cubes_both names l.1 (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩) (!l.2)
    exact (occurs_iff ..).mpr ⟨q,List.mem_append_left _ hq,opposite⟩
  have dropLinks : (names.map link).filter (keep (linked names)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr kept
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    have h := List.all_eq_true.mp kept (0,true) (by simp [link])
    change occurs (linked names) (0,false) = true at h
    simp [noNeg] at h
  change ((names.flatMap cube ++ names.map link).filter (keep (linked names))) = names.flatMap cube
  rw [List.filter_append,keepCubes,dropLinks,List.append_nil]

theorem linked_normalize (names : List Nat) : PureSweep.normalize (linked names) = (linked names).restrict 0 true := by
  rw [ResidualMass.Controls.hub_restrict,← linked_sweep names]
  exact PureSweep.normalize_eq_of_sweep_both (by rw [linked_sweep]; exact cubes_both names)

theorem linked_control :
    (parts ResidualMass.Controls.sample).length = 1 ∧
    (Components.splitRequests ResidualMass.Controls.sample).length = 6 ∧
    ((Components.splitRequests ResidualMass.Controls.sample).map rank).sum = 48 ∧
    (parts (PureSweep.normalize ResidualMass.Controls.sample)).length = 3 ∧
    (requests ResidualMass.Controls.sample).isEmpty = true ∧
    run 0 ResidualMass.Controls.sample = some true := by
  obtain ⟨before,_,calls,mass⟩ := ResidualMass.Controls.three_gates_control
  obtain ⟨after,noneLeft⟩ := ResidualMass.Controls.pre_expansion_control
  have same : PureSweep.normalize ResidualMass.Controls.sample =
      ResidualMass.Controls.sample.restrict 0 true := linked_normalize _
  refine ⟨before,calls,mass,by rw [same]; exact after,?_,?_⟩
  · simpa only [requests,same] using noneLeft
  · decide +kernel

def cascade : Rows :=
  [[(0,true),(1,false)],[(1,true),(2,true)],[(2,false),(3,true)],[(3,false),(2,false)]]

theorem cascade_control : (sweep cascade).length = 3 ∧ (sweep (sweep cascade)).length = 2 ∧
    PureSweep.normalize cascade = [] ∧ run 0 cascade = some true := by decide +kernel

/-- Known polarity-balanced connected images pass through this normalization unchanged. -/
theorem balanced_image_fixed (f : Rows) :
    PureSweep.normalize (PureSweep.connectedImage f) = PureSweep.connectedImage f := by
  rw [PureSweep.normalize_eq_prepare,PureSweep.connectedImage_prepared]

#print axioms linked_sweep
#print axioms linked_normalize
#print axioms linked_control
#print axioms cascade_control
#print axioms balanced_image_fixed

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.PurePreprocess.Controls
