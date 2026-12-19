import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorGroundContext
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorGroundRowsExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GroundContext

open SignedSharing (Source rowHolds)
open Cslib.Logic.PL

set_option maxHeartbeats 3400000
set_option maxRecDepth 3000

def exampleQuery (enforce : Bool) : Query :=
  ([(2,3,4),(0,2,7),(7,3,if enforce then 1 else 0)],(0,1))

def boundary : List Nat := [2,3,4]

def base : CNF Nat :=
  [[(0,true)],[(1,false)],[(2,false),(3,true),(4,true)],[(2,true),(3,false),(4,false)]]

theorem old_skips_both : GroundRows.solve 4 (exampleQuery true) boundary = none ∧
    GroundRows.solve 4 (exampleQuery false) boundary = none := by decide

theorem helpful_compile :
    compile 4 (exampleQuery true) boundary = some (base ++ [[(2,true),(3,true)]]) := by decide

theorem inert_compile :
    compile 4 (exampleQuery false) boundary = some base := by decide

theorem context_decides_helpful : solve 4 (exampleQuery true) boundary = some true := by
  rw [solve,helpful_compile]
  decide

theorem context_skips_inert : solve 4 (exampleQuery false) boundary = none := by
  rw [solve,inert_compile]
  decide

def extendsOn (q : Query) (a : Nat → Bool) : Prop :=
  ∃ b : Nat → Bool, Source q.1 b ∧ b q.2.1 = true ∧ b q.2.2 = false ∧
    ∀ v ∈ boundary, b v = a v

theorem helpful_exact (a : Nat → Bool) :
    extendsOn (exampleQuery true) a ↔ rowHolds (2,3,4) a ∧ (a 2 = true ∨ a 3 = true) := by
  constructor
  · rintro ⟨b,model,high,low,same⟩
    have first : rowHolds (2,3,4) b := model _ List.mem_cons_self
    have left : rowHolds (0,2,7) b := model _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have right : rowHolds (7,3,1) b := model _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    change b 0 = true at high
    change b 1 = false at low
    refine ⟨(Ports.row_congr (a := b) (b := a) (r := (2,3,4)) same).mp first,?_⟩
    change b 0 = b 2 ∨ b 0 = b 7 at left
    rcases left with now | need
    · exact Or.inl ((same 2 (by decide)).symm.trans (now.symm.trans high))
    · have seven : b 7 = true := need.symm.trans high
      change b 7 = b 3 ∨ b 7 = b 1 at right
      rcases right with given | impossible
      · exact Or.inr ((same 3 (by decide)).symm.trans (given.symm.trans seven))
      · rw [seven,low] at impossible
        contradiction
  · rintro ⟨row,cover⟩
    let b := fun v => if v == 0 then true else if v == 1 then false
      else if v == 7 then !a 2 else a v
    have same : ∀ v ∈ boundary, b v = a v := by
      intro v found
      simp only [boundary,List.mem_cons,List.not_mem_nil,or_false] at found
      rcases found with rfl | rfl | rfl <;> rfl
    refine ⟨b,?_,rfl,rfl,same⟩
    intro t used
    simp only [exampleQuery,ite_true,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · exact (Ports.row_congr (a := b) (b := a) (r := (2,3,4)) same).mpr row
    · change true = a 2 ∨ true = !a 2
      cases a 2 <;> simp
    · change (!a 2) = a 3 ∨ (!a 2) = false
      rcases cover with left | right
      · exact Or.inr (by simp [left])
      · rw [right]
        cases a 2 <;> simp

theorem inert_exact (a : Nat → Bool) :
    extendsOn (exampleQuery false) a ↔ rowHolds (2,3,4) a := by
  constructor
  · rintro ⟨b,model,_,_,agrees⟩
    exact (Ports.row_congr (a := b) (b := a) (r := (2,3,4)) agrees).mp
      (model (2,3,4) List.mem_cons_self)
  · intro input
    let b := fun v => if v == 0 || v == 7 then true else if v == 1 then false else a v
    have same : ∀ v ∈ boundary, b v = a v := by
      intro v found
      simp only [boundary,List.mem_cons,List.not_mem_nil,or_false] at found
      rcases found with rfl | rfl | rfl <;> rfl
    refine ⟨b,?_,rfl,rfl,same⟩
    intro t used
    simp only [exampleQuery,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · exact (Ports.row_congr (a := b) (b := a) (r := (2,3,4)) same).mpr input
    · exact Or.inr rfl
    · exact Or.inr rfl

theorem inert_no_binary_projection {g : CNF Nat} (width : ∀ r ∈ g,r.length ≤ 2) :
    ¬ ∀ a, GuardedCoreProjection.Projects g boundary a ↔ extendsOn (exampleQuery false) a := by
  intro alleged
  exact GroundRows.three_free_no_binary_projection (t := (2,3,4)) (by decide) (by decide) (by decide)
    width (fun a => (alleged a).trans (inert_exact a))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GroundContext
