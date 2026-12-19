import ResidualPhaseRelayUnion
import ResidualPhaseSharedRelayFamilies
import Mathlib.Data.List.Perm.Subperm

namespace CanonicalResidual.ProjectionWidth.RelayUnion

open Cslib.Logic.PL
open ChoiceHelly.ExistenceBarrier (binary pivot)

theorem accepts_different_ends :
    SharedRelay.admissible SharedRelay.differentEnds
        (SharedRelay.candidate SharedRelay.differentEnds pivot.1) = false ∧
      admissible SharedRelay.differentEnds (candidate SharedRelay.differentEnds pivot.1) = true := by
  exact ⟨SharedRelay.different_ends_refused,by decide +kernel⟩

theorem different_ends_contracts :
    advance SharedRelay.differentEnds = [[(8,true),(7,true)],[(7,false)]] := by
  decide +kernel

private def broad : CNF Nat :=
  binary ++ [pivot.1,[(3,false),(7,true),(8,true)],[(4,false),(9,true),(10,true)],[(5,false),(8,true)]]

theorem four_literal_union_declined :
    let plan := candidate broad pivot.1
    (boundary plan).length = 4 ∧ taut (boundary plan) = false ∧ admissible broad plan = false := by
  decide +kernel

private def complementary : CNF Nat :=
  binary ++ [pivot.1,[(3,false),(7,true),(8,true)],[(4,false),(7,false),(9,true)],[(5,false),(10,true)],
    [(11,false)]]

theorem wide_tautology_contracts :
    let plan := candidate complementary pivot.1
    (boundary plan).length = 5 ∧ taut (boundary plan) = true ∧ admissible complementary plan = true ∧
      advance complementary = [[(11,false)]] := by
  decide +kernel

theorem equivalent_cnf_has_full_width (r : Clause Nat) (g : CNF Nat)
    (distinct : (r.map Prod.fst).Nodup) (equiv : ∀ a, g.eval a = r.eval a) :
    ∃ c ∈ g, r.length ≤ c.length := by
  let a (n : Nat) := r.contains (n,false)
  have misses (l : Literal Nat) (hl : l ∈ r) : a l.1 ≠ l.2 := by
    rcases l with ⟨n,s⟩
    cases s
    · have found : a n = true := List.contains_iff_mem.mpr hl
      simp [found]
    · intro on
      have negative : (n,false) ∈ r := List.contains_iff_mem.mp on
      have equal := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst distinct)).mp distinct
        (n,true) hl (n,false) negative rfl
      exact Bool.false_ne_true (congrArg Prod.snd equal).symm
  have clauseFalse : r.eval a ≠ true := by
    intro hit
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp hit
    exact misses l hl yes
  have notAll : ¬ ∀ c ∈ g, c.eval a = true := by
    intro all
    exact clauseFalse ((equiv a).symm ▸ (CNF.eval_eq_true_iff ..).mpr all)
  push Not at notAll
  obtain ⟨c,hc,cFalse⟩ := notAll
  have subset : r.map Prod.fst ⊆ c.map Prod.fst := by
    intro n hn
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hn
    let b := Function.update a l.1 l.2
    have rTrue : r.eval b = true :=
      (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [b]⟩
    have gTrue : g.eval b = true := (equiv b).trans rTrue
    obtain ⟨k,hk,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp gTrue c hc)
    have address : k.1 = l.1 := by
      by_contra away
      apply cFalse
      exact (Clause.eval_eq_true_iff ..).mpr ⟨k,hk,by simpa [b,Function.update_of_ne away] using yes⟩
    exact address ▸ List.mem_map_of_mem (f := Prod.fst) hk
  refine ⟨c,hc,?_⟩
  simpa only [List.length_map] using (distinct.subperm subset).length_le

end CanonicalResidual.ProjectionWidth.RelayUnion

#print axioms CanonicalResidual.ProjectionWidth.RelayUnion.accepts_different_ends
#print axioms CanonicalResidual.ProjectionWidth.RelayUnion.different_ends_contracts
#print axioms CanonicalResidual.ProjectionWidth.RelayUnion.wide_tautology_contracts
#print axioms CanonicalResidual.ProjectionWidth.RelayUnion.equivalent_cnf_has_full_width
