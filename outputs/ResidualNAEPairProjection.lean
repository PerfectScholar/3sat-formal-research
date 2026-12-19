import ResidualPairProjection
import ResidualProjectionWidthNeighbors
import ResidualEliminationSearch

/-! Paired ternary blocks can contract to width three or force width five. -/
namespace CanonicalResidual.PairProjection

open Cslib.Logic.PL

def normalized (p : Input) : Key := minimal (encode (project p))

theorem normalized_exact (p : Input) (a : Nat → Bool) :
    Holds a (normalized p) ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true :=
  (holds_minimal a _).trans ((holds_encode _ a).trans (project_exact p a))

namespace NAEBlock

private def pair (x y z : Nat) : CNF Nat :=
  [[(x,true),(y,true),(z,true)],[(x,false),(y,false),(z,false)]]

def shared : Input := (pair 0 1 4 ++ pair 0 2 3 ++ pair 1 2 3,(0,1))

def sharedSummary : Key := {{(2,true),(3,true),(4,false)},{(2,false),(3,false),(4,true)}}

theorem shared_singletons_refuse : ¬ Admissible (encode shared.1) 0 ∧ ¬ Admissible (encode shared.1) 1 := by
  decide

theorem shared_wide_intermediates : (∃ r ∈ eliminate (encode shared.1) 0, r.card = 4) ∧
    (∃ r ∈ eliminate (encode shared.1) 1, r.card = 4) := by
  exact ⟨⟨{(1,true),(4,true),(2,false),(3,false)},by decide,by decide⟩,
    ⟨{(0,true),(4,true),(2,false),(3,false)},by decide,by decide⟩⟩

theorem shared_contraction : normalized shared = sharedSummary := by decide

theorem shared_exact (a : Nat → Bool) : Holds a sharedSummary ↔ ∃ b : Nat → Bool,
    (∀ v, v ≠ 0 → v ≠ 1 → b v = a v) ∧ shared.1.eval b = true := by
  rw [← shared_contraction]
  exact normalized_exact shared a

def separated : Input := (pair 0 1 2 ++ pair 0 3 4 ++ pair 1 5 6,(0,1))

def separatedSummary : Key :=
  {{(2,false),(3,true),(4,true),(5,true),(6,true)},
   {(2,true),(3,false),(4,false),(5,false),(6,false)}}

theorem separated_projection : normalized separated = separatedSummary := by decide

private def boundary : Finset Nat := {2,3,4,5,6}

private def rejects (v : Nat) : Bool := v == 2

private theorem rejected : ¬ Holds rejects separatedSummary := by unfold Holds; decide

private theorem accepts_neighbors : ∀ v ∈ boundary,
    Holds (LocalWitnessRepair.overwrite rejects v (!(rejects v))) separatedSummary := by
  intro v used
  simp only [boundary,Finset.mem_insert,Finset.mem_singleton] at used
  rcases used with rfl | rfl | rfl | rfl | rfl <;> unfold Holds <;> decide

theorem separated_requires_width_five (summary : Key) (exactSummary : ∀ a : Nat → Bool,
    Holds a summary ↔ ∃ b : Nat → Bool, (∀ v, v ≠ 0 → v ≠ 1 → b v = a v) ∧ separated.1.eval b = true) :
    ∃ r ∈ summary, 5 ≤ r.card := by
  have equivalent (a : Nat → Bool) : Holds a summary ↔ Holds a separatedSummary := by
    rw [← separated_projection]
    exact (exactSummary a).trans (normalized_exact separated a).symm
  have no : ¬ Holds rejects summary := fun yes => rejected ((equivalent _).mp yes)
  have yes (v : Nat) (live : v ∈ boundary) :
      Holds (LocalWitnessRepair.overwrite rejects v (!(rejects v))) summary :=
    (equivalent _).mpr (accepts_neighbors v live)
  exact width_of_accepting_neighbors summary rejects boundary no yes

end NAEBlock
end CanonicalResidual.PairProjection

#print axioms CanonicalResidual.PairProjection.normalized_exact
#print axioms CanonicalResidual.PairProjection.NAEBlock.shared_exact
#print axioms CanonicalResidual.PairProjection.NAEBlock.shared_wide_intermediates
#print axioms CanonicalResidual.PairProjection.NAEBlock.separated_requires_width_five
