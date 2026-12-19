import ResidualColourNeighbourhoodBoundaryNAEAffineGuidePropagationLinked
import ResidualColourNeighbourhoodBoundaryNAEAffineGuidePropagationDecision
import ResidualColourNeighbourhoodBoundaryNAEAffineGuideControls

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.Propagation

open Cslib.Logic.PL
open PrefixAutarky.PairChoices (template)
open RankSearch (linked triple tie)

set_option maxRecDepth 24500
set_option maxHeartbeats 22000000

theorem linked_shrinks_without_branching (n : Nat) : reduce 0 (linked n) = [] := by
  apply reduce_empty_of_full
  · intro r used
    obtain ⟨i,_,listed⟩ := List.mem_flatMap.mp used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl <;> simp [triple,tie]
  · exact (recognize_zero (linked n)).trans (linked_accepts_unbounded n)

theorem linked_solve_without_branching (n : Nat) : solve 0 (linked n) = some true := by
  rw [solve,linked_shrinks_without_branching]
  have empty : RankSearch.solve 0 [] = some true := by decide +kernel
  simp [empty]

private def chain : Formula := linked 1 ++ [[(1,false),(3,true),(4,true)],[(3,false),(5,true),(6,true)]]

theorem chain_three_batches :
    (round (init chain)).2.length = 2 ∧
      (round (round (init chain))).2.length = 1 ∧
      (round (round (round (init chain)))).2 = [] ∧ recognize 0 chain = true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem template_needs_branching :
    round (init template) = init template ∧ recognize 0 template = false ∧ recognize 1 template = true := by
  let seed := init template
  have trimmed : AffineSubsumption.trim seed = seed :=
    Prod.ext rfl template_control.1
  have noPins : batch seed = [] := by decide +kernel
  have changed : addBatch seed = seed := by simp [addBatch,noPins]
  have fixed : round seed = seed := by simp [round,trimmed,changed]
  have closed : close seed = seed := Function.iterate_fixed fixed _
  have no : recognize 0 template = false := by
    rw [recognize_zero]
    unfold accepts
    rw [show init template = seed from rfl,closed]
    rw [reported,trimmed]
    simp [seed,init,template]
  have width : ∀ r ∈ template,r.length ≤ 3 := by decide +kernel
  have old : RankSearch.accepts 1 template = true := by
    apply (RankSearch.accepts_exact 1 template width).mpr
    obtain ⟨e,cert⟩ := AffineGuide.accepts_sound template template_control.2.1
    exact ⟨[e],le_rfl,cert⟩
  exact ⟨fixed,no,recognize_retains_prior width old⟩

#eval (recognize 0 (linked 4),(round (init (linked 4))).2.length,
  (round (init chain)).2.length,(round (round (init chain))).2.length,
  (round (round (round (init chain)))).2.length,recognize 0 template,recognize 1 template)

#print axioms linked_shrinks_without_branching
#print axioms linked_solve_without_branching
#print axioms chain_three_batches
#print axioms template_needs_branching

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.Propagation
