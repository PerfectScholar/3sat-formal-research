import ResidualTransversalPaddingNative

/-! Move a forbidden choice into the padded block without growing a conflict component. -/
namespace CanonicalResidual.ConflictTransversal.Padding

open CanonicalResidual.ConflictTransversal
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def movePort (v : Nat) : Nat := if v = 0 then 12 else v

def movedEdges : Edges := threeSquares.map (mapEdge movePort)

theorem moved_rejects : RejectsDummy movedEdges := by
  intro pick hits independent
  apply Bool.eq_false_iff.mpr
  intro selectedPort
  apply threeSquares_noTransversal
  refine ⟨fun v => pick (movePort v),?_,?_⟩
  · intro B used
    obtain ⟨v,inBlock,selected⟩ := hits B used
    refine ⟨v,inBlock,?_⟩
    by_cases moved : v = 0
    · simp [movePort,moved,selectedPort]
    · simpa [movePort,moved] using selected
  · intro e used selected
    exact independent (mapEdge movePort e) (List.mem_map_of_mem used) selected

theorem moved_model : HasTransversal (fourBlocks,movedEdges) := by
  refine ⟨witness,witness_meets,?_⟩
  unfold Independent
  decide

theorem moved_isolated : ∀ e ∈ movedEdges, e.1 ≠ 0 ∧ e.2 ≠ 0 := by decide

private theorem moved_endpoints : ∀ e ∈ movedEdges, e.1 < 13 ∧ e.2 < 13 := by decide

private theorem moved_covered : ∀ e ∈ movedEdges,
    (e.1 = 12 ∨ e.1 ∈ fourBlocks.flatten) ∧ (e.2 = 12 ∨ e.2 ∈ fourBlocks.flatten) := by decide

private theorem moved_loopless : ∀ e ∈ movedEdges, e.1 ≠ e.2 := by decide

theorem moved_degree : TwoNeighbors (fourBlocks,movedEdges) := finite_degree movedEdges 13 moved_endpoints (by decide)

private def movedComponent (v : Nat) : List Nat :=
  if v = 0 then [0] else if v < 4 || v == 12 then [1,2,3,12]
  else if v < 8 then [4,5,6,7] else [8,9,10,11]

theorem moved_components : ComponentsAtMost (fourBlocks,movedEdges) 4 :=
  finite_components movedEdges 13 4 (by decide) moved_endpoints movedComponent (by decide)

theorem moved_size (g : Instance V) :
    (padWith movedEdges g).1.length = g.1.length + 4 * (keys g).length ∧
    (padWith movedEdges g).2.length = g.2.length + 12 * (keys g).length := by
  simpa only [show movedEdges.length = 12 by decide] using padWith_size g movedEdges

theorem moved_padding_rejects_conflictingSingletons : ¬ HasTransversal (padWith movedEdges conflictingSingletons) := by
  intro model
  have original := (padWith_exact _ _ moved_rejects moved_model).mp model
  exact bare_padding_loses_rejection.2 ((pad_exact _).mpr original)

def reduceFour (f : CNF Nat) : Instance (Lift Vertex) := padWith movedEdges (reduce f)

def exactFourDecision : Set (Instance (Lift Vertex)) := {g | ExactShapeAt 4 g ∧ HasTransversal g}

theorem reduceFour_shape (f : CNF Nat) : ExactShapeAt 4 (reduceFour f) :=
  padWith_shape _ movedEdges 4 (by decide) (reduce_shape f) moved_degree moved_components moved_covered moved_loopless

theorem reduceFour_poly : ComputableInPolyTime reduceFour encCNF (encInstance encLift) :=
  (padWith_poly movedEdges).comp reduce_poly

theorem reduceFour_exact (f : CNF Nat) : f ∈ ThreeSATThree ↔ reduceFour f ∈ exactFourDecision := by
  have original : f ∈ ThreeSATThree ↔ HasTransversal (reduce f) :=
    (reduce_exact f).trans (and_iff_right (reduce_shape f))
  change f ∈ ThreeSATThree ↔ ExactShapeAt 4 (reduceFour f) ∧ HasTransversal (padWith movedEdges (reduce f))
  rw [and_iff_right (reduceFour_shape f),padWith_exact _ _ moved_rejects moved_model]
  exact original

theorem exactFourDecision_hard : NPHard (encInstance encLift) exactFourDecision :=
  ThreeSATThree_npHard.trans ⟨reduceFour,reduceFour_poly,reduceFour_exact⟩

end CanonicalResidual.ConflictTransversal.Padding

#print axioms CanonicalResidual.ConflictTransversal.Padding.moved_rejects
#print axioms CanonicalResidual.ConflictTransversal.Padding.moved_model
#print axioms CanonicalResidual.ConflictTransversal.Padding.moved_components
#print axioms CanonicalResidual.ConflictTransversal.Padding.moved_size
#print axioms CanonicalResidual.ConflictTransversal.Padding.moved_padding_rejects_conflictingSingletons
#print axioms CanonicalResidual.ConflictTransversal.Padding.reduceFour_shape
#print axioms CanonicalResidual.ConflictTransversal.Padding.reduceFour_poly
#print axioms CanonicalResidual.ConflictTransversal.Padding.exactFourDecision_hard
