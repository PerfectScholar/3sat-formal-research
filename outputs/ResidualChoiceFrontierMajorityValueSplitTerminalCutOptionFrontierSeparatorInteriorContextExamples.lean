import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorInteriorContext
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorGroundContextExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GroundContext

open SignedSharing (Source rowHolds)
open Cslib.Logic.PL

set_option maxHeartbeats 3300000
set_option maxRecDepth 3000

def interiorQuery (restrict : Bool) : Query :=
  ([(2,8,8),(8,3,4),(0,2,7),(7,3,if restrict then 1 else 0)],(0,1))

theorem interior_layout (restrict : Bool) :
    let d := Shared.layout (interiorQuery restrict) boundary
    d.2.2.1 = [] ∧ (d.2.2.2.map (LocalScope.scope boundary)) = [[2,3,4],[2,3]] := by
  cases restrict <;> decide

theorem interior_old_skips :
    solve 4 (interiorQuery true) boundary = none ∧ solve 4 (interiorQuery false) boundary = none := by decide

def interiorBase : CNF Nat :=
  [[(0,true)],[(1,false)],[(2,true),(3,false),(4,false)],[(2,false),(3,true),(4,true)]]

theorem interior_helpful_compile :
    compileAt 3 4 (interiorQuery true) boundary = some (interiorBase ++ [[(2,true),(3,true)]]) := by decide

theorem interior_inert_compile :
    compileAt 3 4 (interiorQuery false) boundary = some interiorBase := by decide

theorem interior_solves_helpful : solveAt 3 4 (interiorQuery true) boundary = some true := by
  rw [solveAt,interior_helpful_compile]
  decide

theorem interior_skips_inert : solveAt 3 4 (interiorQuery false) boundary = none := by
  rw [solveAt,interior_inert_compile]
  decide

theorem interior_projection (restrict : Bool) (a : Nat → Bool) :
    extendsOn (interiorQuery restrict) a ↔ extendsOn (exampleQuery restrict) a := by
  let port := if restrict then 1 else 0
  constructor
  · rintro ⟨b,model,yes,no,agrees⟩
    refine ⟨b,?_,yes,no,agrees⟩
    have aliased : b 2 = b 8 := by
      have eq : rowHolds (2,8,8) b := model _ List.mem_cons_self
      exact eq.elim id id
    have interior : rowHolds (8,3,4) b := model _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro t used
    simp only [exampleQuery,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · change b 2 = b 3 ∨ b 2 = b 4
      rw [aliased]
      exact interior
    · exact model _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact model _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · rintro ⟨b,model,yes,no,agrees⟩
    let c := fun v => if v == 8 then b 2 else b v
    have agreement : ∀ v ∈ boundary, c v = a v := by
      intro v used
      have original := agrees v used
      simp only [boundary,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl | rfl <;> exact original
    refine ⟨c,?_,yes,no,agreement⟩
    intro t used
    simp only [interiorQuery,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact model _ List.mem_cons_self
    · exact model _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · have last : rowHolds (7,3,port) b :=
        model _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      cases restrict <;> exact last

theorem interior_inert_no_binary_projection {g : CNF Nat} (width : ∀ r ∈ g,r.length ≤ 2) :
    ¬ ∀ a, GuardedCoreProjection.Projects g boundary a ↔ extendsOn (interiorQuery false) a := by
  intro proposed
  exact inert_no_binary_projection width (fun a => (proposed a).trans (interior_projection false a))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GroundContext
