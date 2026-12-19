import ResidualProbeSharedSeedPairFixedPointNative

/-! Two fixed points of the same order and size with opposite answers at the same budget. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Tie.FixedPoint.Coverage

open Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators

def cycleSix : Edges := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]

def twoTriangles : Edges := [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)]

private theorem loopless_of_distinct {g : Edges} (distinct : ∀ e ∈ g,e.1 ≠ e.2) :
    Loopless g :=
  fun v h => distinct (v,v) h rfl

theorem cycle_loopless : Loopless cycleSix :=
  loopless_of_distinct (by decide +kernel)

theorem triangles_loopless : Loopless twoTriangles :=
  loopless_of_distinct (by decide +kernel)

theorem padded_order (g : Edges) : (vertices (pad g)).toFinset.card = 7*(vertices g).toFinset.card := by
  have names : (vertices (pad g)).toFinset = cells (vertices g).toFinset (fun _ => Finset.univ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,i,rfl⟩ := vertices_pad.mp (List.mem_toFinset.mp hx)
      exact mem_cells.mpr ⟨v,List.mem_toFinset.mpr hv,i,Finset.mem_univ _,rfl⟩
    · intro hx
      obtain ⟨v,hv,i,_,rfl⟩ := mem_cells.mp hx
      exact List.mem_toFinset.mpr (vertices_pad.mpr ⟨v,List.mem_toFinset.mp hv,i,rfl⟩)
  rw [names,card_cells]
  simp [Nat.mul_comm]

theorem padded_rows (g : Edges) : (pad g).length = g.length+14*(vertices g).length := by
  have added (vs : List Nat) : (vs.flatMap frame).length = 14*vs.length := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp [frame,localEdges,ih,Nat.mul_succ,Nat.add_comm]
      omega
  simp [pad,added]

theorem same_counts :
    (vertices (pad cycleSix)).toFinset.card = 42 ∧ (pad cycleSix).length = 90 ∧
    (vertices (pad twoTriangles)).toFinset.card = 42 ∧ (pad twoTriangles).length = 90 := by
  rw [padded_order,padded_order,padded_rows,padded_rows]
  decide +kernel

private theorem cycle_yes : within (cycleSix,3) := by
  let s : Finset Nat := {0,2,4}
  refine ⟨s,?_,by decide⟩
  show edgeCover cycleSix s
  unfold edgeCover
  decide +kernel

private theorem triangles_no : ¬within (twoTriangles,3) := by
  rintro ⟨s,hit,size⟩
  let small := s ∩ Finset.range 6
  have inside (e : Nat × Nat) (he : e ∈ twoTriangles) : e.1 < 6 ∧ e.2 < 6 := by
    exact (by decide +kernel : ∀ e ∈ twoTriangles,e.1 < 6 ∧ e.2 < 6) e he
  have works : edgeCover twoTriangles small := fun e he =>
    (hit e he).imp (fun h => Finset.mem_inter.mpr ⟨h,Finset.mem_range.mpr (inside e he).1⟩)
      (fun h => Finset.mem_inter.mpr ⟨h,Finset.mem_range.mpr (inside e he).2⟩)
  have cap : small.card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans size
  have charge : ∀ s ∈ (Finset.range 6).powerset,
      (∀ e ∈ twoTriangles,e.1 ∈ s ∨ e.2 ∈ s) → 4 ≤ s.card := by decide +kernel
  have lower := charge small (Finset.mem_powerset.mpr Finset.inter_subset_right) works
  omega

private theorem shifted_budget {g : Edges} (n : (vertices g).toFinset.card = 6) :
    within (pad g,27) ↔ within (g,3) := by
  have cost : 4*(vertices g).toFinset.card+3 = 27 := by rw [n]
  have exactBound := budget_iff g 3
  rw [cost] at exactBound
  exact exactBound

theorem fixed_opposite_answers :
    (simplify (pad cycleSix) = none ∧ within (pad cycleSix,27)) ∧
    (simplify (pad twoTriangles) = none ∧ ¬within (pad twoTriangles,27)) :=
  ⟨⟨pad_fixed cycle_loopless,(shifted_budget (g := cycleSix) (by decide +kernel)).mpr cycle_yes⟩,
   ⟨pad_fixed triangles_loopless,fun h =>
     triangles_no ((shifted_budget (g := twoTriangles) (by decide +kernel)).mp h)⟩⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Tie.FixedPoint.Coverage
