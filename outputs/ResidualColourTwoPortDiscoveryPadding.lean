import ResidualColourTwoPortDiscoveryRun

namespace CanonicalResidual.ColourApexFold.TwoPortProjection.Discovery

open LargeGirthPadding (pad names image_zero image_last image_private image_high_iff
  image_high_unique original_mem original_bound kept_vertex vertex_image link_cases)
open SquareParityPadding (Scoped Loopless original)

private theorem mem_names_iff {g : Graph} {i x : Nat} : x ∈ names g i ↔
    ∃ j,0 < j ∧ j < 22 ∧ x = LargeGirthPadding.image g i j := by
  constructor
  · intro used
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp used
    have small := List.mem_range.mp hk
    refine ⟨k+1,by omega,by omega,?_⟩
    rw [image_private (g := g) (i := i) (j := k+1) (by omega) (by omega),Nat.add_sub_cancel]
  · rintro ⟨j,positive,small,rfl⟩
    rw [image_private positive small]
    exact List.mem_map_of_mem (List.mem_range.mpr (by omega))

theorem padded_tile_enclosed {g : Graph} (scope : Scoped g) (loopless : Loopless g)
    {i : Nat} (hi : i < g.2.length) :
    Enclosed (PairQuotient.normalize (pad g)) (original g i) (names g i) := by
  have endpoints := scope _ (original_mem hi)
  have bounds := original_bound scope hi
  have highOf {x : Nat} (hx : x ∈ names g i) : ApexLift.bound g ≤ x := by
    obtain ⟨j,hpos,hsmall,rfl⟩ := mem_names_iff.mp hx
    exact (image_high_iff scope hi (j := j) (by omega)).mpr ⟨hpos,hsmall⟩
  refine ⟨kept_vertex endpoints.1,kept_vertex endpoints.2,loopless _ (original_mem hi),?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,_,hsmall,rfl⟩ := mem_names_iff.mp hx
    exact vertex_image scope hi (a := j) (by omega)
  · exact fun h => (Nat.not_le_of_gt bounds.1) (highOf h)
  · exact fun h => (Nat.not_le_of_gt bounds.2) (highOf h)
  · intro x hx y hy link
    obtain ⟨a,apos,asmall,xa⟩ := mem_names_iff.mp hx
    have xIn : x ∈ (pad g).1 := by rw [xa]; exact vertex_image scope hi (a := a) (by omega)
    rw [PairQuotient.normalize_adjacent (g := pad g) xIn hy] at link
    obtain ⟨j,hj,b,c,bsmall,csmall,_,xb,yc⟩ := link_cases link
    obtain ⟨rfl,rfl⟩ := image_high_unique scope hi hj (a := a) (by omega) bsmall
      (xa ▸ highOf hx) (xa.symm.trans xb)
    by_cases cz : c = 0
    · subst c
      exact .inl (yc.trans (image_zero g i))
    by_cases cl : c = 22
    · subst c
      exact .inr (.inl (yc.trans (image_last g i)))
    exact .inr (.inr (mem_names_iff.mpr ⟨c,by omega,by omega,yc⟩))

theorem locate_padded {g : Graph} (scope : Scoped g) (loopless : Loopless g) {i cap : Nat}
    (used : i < g.2.length) (budget : 21 ≤ cap) :
    locate cap (PairQuotient.normalize (pad g)) ≠ none := by
  have size : (names g i).length = 21 := by simp [names]
  have nonempty : names g i ≠ [] := by
    intro empty
    rw [empty] at size
    contradiction
  exact locate_complete (eligibleRegion_exact.mpr
    ⟨⟨nonempty,size.le.trans budget⟩,padded_tile_enclosed scope loopless used⟩)

theorem padded_not_fixed {g : Graph} (scope : Scoped g) (loopless : Loopless g) {i cap : Nat}
    (used : i < g.2.length) (budget : 21 ≤ cap) :
    let h := PairQuotient.normalize (pad g)
    step cap h ≠ some h := by
  dsimp only
  intro h
  exact locate_padded scope loopless used budget ((step_fixed_iff cap _).mp h)

private def twoJoined : Graph := ([0,1,2,3],[(0,2),(0,3),(1,2),(1,3),(2,3)])

theorem automatic_equality_example : run 2 twoJoined = some ([0],[]) := by decide +kernel

theorem automatic_opposed_example : run 2 (twoJoined.1,(0,1)::twoJoined.2) = none := by decide +kernel

theorem automatic_budget_control : run 1 (twoJoined.1,(0,1)::twoJoined.2) =
    some (PairQuotient.normalize (twoJoined.1,(0,1)::twoJoined.2)) := by decide +kernel

end CanonicalResidual.ColourApexFold.TwoPortProjection.Discovery
