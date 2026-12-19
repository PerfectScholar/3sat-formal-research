import ResidualChoiceFrontierMajorityValueSplitTerminalCut

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut

open Merge (Edges Walk)
open SignedSharing (Source rowHolds)

def positiveTriangle : Query := ([(0,1,2),(2,0,1)],0,1)
def negativeTriangle : Query := ([(0,1,2),(2,0,1),(1,0,2)],0,1)

theorem triangles_same_support : (support positiveTriangle.1).toFinset =
    (support negativeTriangle.1).toFinset := by decide

theorem positiveTriangle_sat : Pinned positiveTriangle := by
  refine ⟨fun v => v != 1,?_,rfl,rfl⟩
  intro r present
  simp only [positiveTriangle,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl
  · exact .inr rfl
  · exact .inl rfl

theorem negativeTriangle_unsat : ¬ Pinned negativeTriangle := by
  rintro ⟨b,model,lo,hi⟩
  have a : b 0 = b 1 ∨ b 0 = b 2 := model (0,1,2) (by decide)
  have c : b 1 = b 0 ∨ b 1 = b 2 := model (1,0,2) (by decide)
  rw [show b 0 = true from lo,show b 1 = false from hi] at a c
  have collision := (a.resolve_left (by decide)).trans ((c.resolve_left (by decide)).symm)
  contradiction

theorem positiveTriangle_needs_two {marks : Edges} (valid : Cut positiveTriangle marks) : 2 ≤ marks.length := by
  have direct : (0,1) ∈ marks := by
    by_contra miss
    exact valid.2.2 (Relation.ReflTransGen.single (.inl (mem_remove.mpr ⟨by decide,miss⟩)))
  have route : (0,2) ∈ marks ∨ (1,2) ∈ marks := by
    by_cases used : (0,2) ∈ marks
    · exact .inl used
    · refine .inr ?_
      by_contra other
      have p : Walk (remove (support positiveTriangle.1) marks) 0 2 :=
        Relation.ReflTransGen.single (.inl (mem_remove.mpr ⟨by decide,used⟩))
      exact valid.2.2 (p.tail (.inr (mem_remove.mpr ⟨by decide,other⟩)))
  rcases marks with _ | ⟨e,_ | ⟨f,rest⟩⟩
  · simp at direct
  · simp only [List.mem_singleton] at direct route
    rw [← direct] at route
    rcases route with falseCase | falseCase
    · exact ((by decide : (0,2) ≠ (0,1)) falseCase).elim
    · exact ((by decide : (1,2) ≠ (0,1)) falseCase).elim
  · simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem positiveTriangle_covered : oneException (component (support positiveTriangle.1) 0) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem negativeTriangle_covered : oneException (component (support negativeTriangle.1) 0) = true := by
  decide +kernel

theorem positiveTriangle_decided : decide positiveTriangle = some true := by
  obtain ⟨b,answer⟩ := decide_total (q := positiveTriangle) positiveTriangle_covered
  have value := (decide_sound answer).mpr positiveTriangle_sat
  rwa [value] at answer

theorem negativeTriangle_decided : decide negativeTriangle = some false := by
  obtain ⟨b,answer⟩ := decide_total (q := negativeTriangle) negativeTriangle_covered
  have value := Bool.eq_false_iff.mpr (fun hit => negativeTriangle_unsat ((decide_sound answer).mp hit))
  rwa [value] at answer

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut
