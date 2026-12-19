import ResidualAffineSignalExteriorOneSignalAdvance
import ResidualAffineSignalExteriorOneSignalObstruction
import ResidualAffineSignalExteriorParityClosureControls

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.OneSignal.Controls

open Cslib Cslib.Logic.PL PhaseJoin
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context (Phases accepts)
open Obstruction (point pairTest binary_from_pairs affine_from_triple testState testState_exact)
open MixedSummary.Small (Stamped)

set_option maxRecDepth 14500
set_option maxHeartbeats 9500000

private def names : List Nat := [0,1,2,3]
private def h : Nat := 4
private def p0 : Pins := point false false false false
private def p1 : Pins := point true false false false
private def p2 : Pins := point false true false false
private def p3 : Pins := point true true false false
private def p5 : Pins := point true false true false
private def p7 : Pins := point true true true false
private def p8 : Pins := point false false false true
private def positive : Phases := [p8,p2,p1,p5,p7]
private def exterior : Phases := [p0,p8,p2,p1,p5,p3,p7]

private def frame : CNF Nat :=
  [[(2,false),(0,true)],[(3,false),(0,false)],[(3,false),(1,false)],[(3,false),(2,false)]]

theorem shared_exterior : ProjectedPins.run (frame,7) names = some exterior := by decide +kernel

private theorem stamped_point (x y z w : Bool) : Stamped names (point x y z w) := by
  cases x <;> cases y <;> cases z <;> cases w <;> rfl

theorem both_require_an_extension {g : State} (scope : Scoped g names) (valid : ∀ p ∈ positive,Admits g p) :
    Admits g p0 ∧ Admits g p3 := by
  have marked (t : Pins) (used : t ∈ positive) : Stamped names t := by
    simp only [positive,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl <;> apply stamped_point
  have hint := fun t ht => (valid t ht).2
  have yes1 := valid p1 (by simp [positive])
  have yes2 := valid p2 (by simp [positive])
  have yes5 := valid p5 (by simp [positive])
  have yes7 := valid p7 (by simp [positive])
  have pair0 : pairTest names positive p0 = true := by decide +kernel
  have pair3 : pairTest names positive p3 = true := by decide +kernel
  have mix0 : ∀ v ∈ names,AffineHull.bit p0 v = AffineHull.bit p2 v + (AffineHull.bit p5 v + AffineHull.bit p7 v) := by
    intro v used
    simp only [names,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;> decide
  have mix3 : ∀ v ∈ names,AffineHull.bit p3 v = AffineHull.bit p1 v + (AffineHull.bit p5 v + AffineHull.bit p7 v) := by
    intro v used
    simp only [names,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;> decide
  exact ⟨⟨affine_from_triple scope.1 yes2.1 yes5.1 yes7.1 mix0,
      binary_from_pairs (by decide) (stamped_point _ _ _ _) marked scope.2 hint pair0⟩,
    ⟨affine_from_triple scope.1 yes1.1 yes5.1 yes7.1 mix3,
      binary_from_pairs (by decide) (stamped_point _ _ _ _) marked scope.2 hint pair3⟩⟩

private def parityFrame : State :=
  ([⟨[h,0,1,2,3],true⟩], [[(0,true),(h,false)],[(1,false),(h,false)]])

private theorem frameClassifies :
    exterior.all (fun p => (testState parityFrame (put h false p) || testState parityFrame (put h true p)) == positive.contains p) = true := by
  decide +kernel

theorem a_shared_signal_suffices : Scoped parityFrame (h::names) ∧
    ∀ p ∈ exterior,AdmitsOne h parityFrame p ↔ p ∈ positive := by
  constructor
  · constructor
    · intro e used
      obtain rfl := List.mem_singleton.mp used
      exact List.Subset.refl _
    · intro r used
      rcases List.mem_cons.mp used with rfl | last
      · refine ⟨Nat.le_refl 2,fun l hl => ?_⟩
        rcases List.mem_cons.mp hl with rfl | last
        · simp [h,names]
        obtain rfl := List.mem_singleton.mp last
        simp [h,names]
      · obtain rfl := List.mem_singleton.mp last
        refine ⟨Nat.le_refl 2,fun l hl => ?_⟩
        rcases List.mem_cons.mp hl with rfl | last
        · simp [h,names]
        obtain rfl := List.mem_singleton.mp last
        simp [h,names]
  · intro p used
    have observed := beq_iff_eq.mp (List.all_eq_true.mp frameClassifies p used)
    rw [← List.contains_iff_mem,← observed,Bool.or_eq_true,testState_exact,testState_exact]
    simp [AdmitsOne,Bool.exists_bool]

theorem search_finds_shared_signal : (search 7 (h,names,exterior,positive)).isSome = true := by
  have inside : positive ⊆ exterior := fun p used => by
    simp only [positive,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl <;> simp [exterior]
  exact (search_iff inside (by decide)).mpr ⟨parityFrame,a_shared_signal_suffices⟩

private def wide : State :=
  ([⟨[3,4,5],true⟩], [[(3,false),(0,true)],[(4,false),(1,true)],[(5,false),(2,true)],[(0,false),(2,false)]])

theorem previous_six_profile_fixed_point_now_contracts : ParityCut.Closure.close 2 wide = wide ∧
    (advance 1 wide).map ParityCut.Closure.live = some 4 := by
  exact ⟨ParityCut.Closure.Controls.wider_projection_remains_fixed.2,by decide +kernel⟩

theorem six_profile_case_decided : solve 1 1 wide = some true := by decide +kernel

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.OneSignal.Controls
