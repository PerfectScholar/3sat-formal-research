import ResidualProbeSharedSeedPairSaturationCloneHardNative

/-! Check a sharp local threshold and equally sized fixed points with opposite answers. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SaturationClones.Coverage

open Cslib.Logic.PL Cslib.Complexity
open DoubleCover.Tie.FixedPoint (pad mem_cells)

def cliqueEight : Edges :=
  (List.range 8).flatMap fun u => ((List.range 8).filter fun v => u < v).map (u, ·)

theorem degree_seven_control :
    (∀ v ∈ vertices cliqueEight,(Pivot.neighbors cliqueEight v).length = 7) ∧
      TwoBoundary.screen cliqueEight 0 1 [2,3,4,5,6,7] = true := by
  decide +kernel

theorem blow_order (g : Edges) : (vertices (blow g)).toFinset.card = 7*(vertices g).toFinset.card := by
  have names : (vertices (blow g)).toFinset = allCopies (vertices g).toFinset := by
    ext x
    constructor
    · intro h
      obtain ⟨v,hv,i,rfl⟩ := vertices_blow.mp (List.mem_toFinset.mp h)
      exact block_mem (List.mem_toFinset.mpr hv) i
    · intro h
      obtain ⟨v,hv,i,_,rfl⟩ := mem_cells.mp h
      exact List.mem_toFinset.mpr (vertices_blow.mpr ⟨v,List.mem_toFinset.mp hv,i,rfl⟩)
  rw [names,block_count]

theorem copy_count (e : Nat × Nat) : (copies e).length = 49 := by rfl

theorem blow_rows (g : Edges) : (blow g).length = 49*g.length := by
  induction g with
  | nil => rfl
  | cons e tail ih =>
    change (copies e ++ blow tail).length = 49*(e :: tail).length
    rw [List.length_append,copy_count,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

open DoubleCover.Tie.FixedPoint.Coverage (cycleSix twoTriangles)

def positive : Edges := blow (pad cycleSix)
def negative : Edges := blow (pad twoTriangles)

theorem matched_sizes :
    (vertices positive).toFinset.card = 294 ∧ positive.length = 4410 ∧
    (vertices negative).toFinset.card = 294 ∧ negative.length = 4410 := by
  obtain ⟨a,b,c,d⟩ := DoubleCover.Tie.FixedPoint.Coverage.same_counts
  simp only [positive,negative,blow_order,blow_rows,a,b,c,d]
  decide

theorem matched_fixed_answers :
    (TwoBoundary.Saturation.simplify positive = none ∧ DoubleCover.Tie.FixedPoint.within (positive,189)) ∧
    (TwoBoundary.Saturation.simplify negative = none ∧ ¬DoubleCover.Tie.FixedPoint.within (negative,189)) := by
  obtain ⟨⟨_,yes⟩,_,no⟩ := DoubleCover.Tie.FixedPoint.Coverage.fixed_opposite_answers
  exact ⟨⟨saturated_fixed DoubleCover.Tie.FixedPoint.Coverage.cycle_loopless,
      (blow_budget (pad cycleSix) 27).mpr yes⟩,
    ⟨saturated_fixed DoubleCover.Tie.FixedPoint.Coverage.triangles_loopless,
      fun h => no ((blow_budget (pad twoTriangles) 27).mp h)⟩⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SaturationClones.Coverage
