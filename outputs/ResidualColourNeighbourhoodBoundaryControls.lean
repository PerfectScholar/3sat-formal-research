import ResidualColourNeighbourhoodBoundary

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary

open ColourApexFold (Graph)
open ColourApexFold.SquareParityPadding (Scoped)

set_option maxRecDepth 16000
set_option maxHeartbeats 950000

private def separate : Graph := ([0,1,2,3,4,5,6],[(0,1),(1,2),(2,3),(3,4),(4,5),(5,6)])
private def linked : Graph := (separate.1,(1,4) :: separate.2)
private def ports : List Nat := [0,2,3,5,6]
private def separateReport : Summary := ([2],[[([5,3],false)],[([6,3],true)]])
private def linkedReport : Summary := ([2],[[([3,0],true)],[([5,0],true)],[([6,0],false)]])

theorem component_link_changes_summary :
    summarize ((separate,[2]),ports) = some separateReport ∧
      summarize ((linked,[2]),ports) = some linkedReport := by
  decide

private def originalWord : Word := ([2],[6])
private def rightFlip : Word := ([2],[3,5])
private def onePortFlip : Word := ([2],[5,6])

theorem component_flip_boundary_checks :
    checkFits ports separateReport originalWord = true ∧
      checkFits ports separateReport rightFlip = true ∧
      checkFits ports separateReport onePortFlip = false ∧
      checkFits ports linkedReport originalWord = false ∧
      checkFits ports linkedReport rightFlip = true := by
  decide

private theorem separate_scope : Scoped separate := by
  intro e used
  have checked : separate.2.all (fun e => separate.1.contains e.1 && separate.1.contains e.2) = true := by decide
  simpa only [Bool.and_eq_true,List.contains_iff_mem] using List.all_eq_true.mp checked e used

private theorem linked_scope : Scoped linked := by
  intro e used
  obtain rfl | other := List.mem_cons.mp used
  · decide
  · exact separate_scope e other

theorem one_new_edge_forbids_the_old_boundary_word :
    Extends ((separate,[2]),ports) (wordPaint originalWord) ∧
      ¬ Extends ((linked,[2]),ports) (wordPaint originalWord) ∧
      Extends ((linked,[2]),ports) (wordPaint rightFlip) := by
  have seen : ports ⊆ separate.1 := by
    intro v used
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (show ports.all separate.1.contains = true by decide) v used)
  have original : Fits ports separateReport (wordPaint originalWord) :=
    (check_fits_exact _ _ _).mp component_flip_boundary_checks.1
  have incompatible : ¬ Fits ports linkedReport (wordPaint originalWord) :=
    fun h => Bool.false_ne_true (component_flip_boundary_checks.2.2.2.1.symm.trans ((check_fits_exact _ _ _).mpr h))
  have flipped : Fits ports linkedReport (wordPaint rightFlip) :=
    (check_fits_exact _ _ _).mp component_flip_boundary_checks.2.2.2.2
  have separateExact := summarize_exact (third := [2]) separate_scope seen (wordPaint originalWord)
  have linkedExact := summarize_exact (third := [2]) linked_scope seen (wordPaint originalWord)
  have flippedExact := summarize_exact (third := [2]) linked_scope seen (wordPaint rightFlip)
  rw [component_link_changes_summary.1,Option.elim_some] at separateExact
  rw [component_link_changes_summary.2,Option.elim_some] at linkedExact flippedExact
  exact ⟨separateExact.mp original,fun h => incompatible (linkedExact.mpr h),flippedExact.mp flipped⟩

#print axioms component_link_changes_summary
#print axioms component_flip_boundary_checks
#print axioms one_new_edge_forbids_the_old_boundary_word

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary
