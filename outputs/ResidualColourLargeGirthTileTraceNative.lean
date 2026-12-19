import ResidualColourLargeGirthTileTrace
import ResidualColourApexFoldNative

namespace CanonicalResidual.ColourApexFold.LargeGirthPadding

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev H := encPair V (encList E)
private abbrev Q := encPair (encPair H H) N
private abbrev B := encBool
private abbrev L := encPair V N

set_option maxHeartbeats 480000

theorem permits_equal_poly : ComputableInPolyTime LargeGirthTilePhases.permitsEqual V B := by
  let code := binary_add' (snd V N) (const (encOut := N) 1)
  exact anyWithInput (test := fun (r : List Nat) j => !r.contains (j+1))
    (const (encOut := V) (List.range 21)) (bool_not.comp (contains (fst V N) code))

private theorem relevant_positions_poly : ComputableInPolyTime
    (fun p : List Nat × Nat => ((List.range 21).filter fun j => p.1.contains (p.2+j)).map (·+1)) L V := by
  let p := fst L N
  let j := snd L N
  let label := binary_add' p.snd' j
  have visible := filterWithInput (test := fun (p : List Nat × Nat) j => p.1.contains (p.2+j))
    (const (encOut := V) (List.range 21)) (contains p.fst' label)
  exact (map (binary_add' (id' (encIn := N)) (const (encOut := N) 1))).comp visible

theorem kept_local_poly : ComputableInPolyTime (fun p : (Graph × Graph) × Nat => keptLocal p.1.1 p.1.2 p.2) Q V := by
  let graphs := fst (encPair H H) N
  let source := graphs.fst'
  let vertices := graphs.snd'.fst'
  let i := snd (encPair H H) N
  let start := binary_add' (ApexLift.bound_poly.comp source) (binary_mul' (const (encOut := N) 21) i)
  exact relevant_positions_poly.comp (vertices.prod start)

attribute [local irreducible] keptLocal LargeGirthTilePhases.permitsEqual in
theorem local_phase_bits_poly : ComputableInPolyTime
    (fun p : (Graph × Graph) × Nat => localPhaseBits p.1.1 p.1.2 p.2) Q (encPair B B) :=
  (permits_equal_poly.comp kept_local_poly).prod (const (encOut := B) true)

private def privatePositions : List Nat := (List.range 21).map (·+1)

private theorem private_positions_nodup : privatePositions.Nodup :=
  List.nodup_range.map (fun _ _ equal => Nat.add_right_cancel equal)

private theorem private_position_iff {x : Nat} : x ∈ privatePositions ↔ 0 < x ∧ x < 22 := by
  constructor
  · intro used
    obtain ⟨j,whereJ,rfl⟩ := List.mem_map.mp used
    have small := List.mem_range.mp whereJ
    omega
  · rintro ⟨positive,bounded⟩
    exact List.mem_map.mpr ⟨x-1,List.mem_range.mpr (by omega),by omega⟩

theorem permits_equal_iff_count {r : List Nat} (unique : r.Nodup) (small : r ⊆ privatePositions) :
    LargeGirthTilePhases.permitsEqual r = true ↔ r.length < 21 := by
  constructor
  · intro yes
    obtain ⟨j,positive,bounded,missing⟩ := LargeGirthTilePhases.same_requires_missing
      ((LargeGirthTilePhases.permits_equal_exact r).mp yes)
    let kept := privatePositions.filter r.contains
    have proper : kept.length < privatePositions.length := List.length_filter_lt_length_iff_exists.mpr
      ⟨j,private_position_iff.mpr ⟨positive,bounded⟩,by simpa using missing⟩
    have subset : r ⊆ kept := fun x used => List.mem_filter.mpr ⟨small used,List.contains_iff_mem.mpr used⟩
    exact (unique.length_le_of_subset subset).trans_lt (by simpa [privatePositions] using proper)
  · intro shorter
    apply (LargeGirthTilePhases.permits_equal_exact r).mpr
    by_contra absent
    have covers : privatePositions ⊆ r := by
      intro x used
      by_contra missing
      obtain ⟨positive,bounded⟩ := private_position_iff.mp used
      exact absent (LargeGirthTilePhases.same_if_missing positive bounded missing)
    have tooMany := private_positions_nodup.length_le_of_subset covers
    have length_ : 21 ≤ r.length := by simpa [privatePositions] using tooMany
    exact (Nat.not_le_of_gt shorter) length_

theorem local_phase_bits_by_count (g h : Graph) (i : Nat) :
    localPhaseBits g h i = (decide (((names g i).filter h.1.contains).length < 21),true) := by
  have unique : (keptLocal g h i).Nodup :=
    ((List.nodup_range).filter _).map (fun _ _ equal => Nat.add_right_cancel equal)
  have bounded : keptLocal g h i ⊆ privatePositions := by
    intro x used
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
    exact List.mem_map_of_mem (List.mem_filter.mp hj).1
  have size : (keptLocal g h i).length = ((names g i).filter h.1.contains).length := by
    simpa only [List.length_map] using congrArg List.length (kept_local_names g h i)
  refine Prod.ext ?_ rfl
  change LargeGirthTilePhases.permitsEqual (keptLocal g h i) = _
  apply Bool.eq_iff_iff.mpr
  rw [permits_equal_iff_count unique bounded,decide_eq_true_eq,size]

theorem intact_no_equality : LargeGirthTilePhases.permitsEqual ((List.range 21).map (·+1)) = false := by
  decide +kernel

theorem one_deleted_allows_equality :
    LargeGirthTilePhases.permitsEqual (((List.range 21).map (·+1)).filter (· != 5)) = true := by
  decide +kernel

end CanonicalResidual.ColourApexFold.LargeGirthPadding
