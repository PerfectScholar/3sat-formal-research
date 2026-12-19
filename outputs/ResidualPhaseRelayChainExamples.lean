import ResidualPhaseRelayChain
import ResidualPhaseChoiceExistenceBarrier
import ResidualWideClauseCount

namespace CanonicalResidual.ProjectionWidth.RelayChain

open Cslib.Logic.PL
open ChoiceHelly.ExistenceBarrier (binary pivot)

private def four : CNF Nat :=
  binary ++ [pivot.1,[(3,false),(7,true),(8,true)],[(4,false),(9,true),(10,true)],[(5,false),(8,true)]]

theorem four_literal_chain :
    RelayUnion.admissible four (RelayUnion.candidate four pivot.1) = false ∧
    admissible four (RelayUnion.candidate four pivot.1) = true ∧
    advance four = [[(7,true),(9,true),(0,true)],[(0,false),(10,true),(8,true)]] := by
  decide +kernel

private def six : CNF Nat :=
  binary ++ [pivot.1,[(3,false),(7,true),(8,true)],[(4,false),(9,true),(10,true)],[(5,false),(11,true),(12,true)],
    [(13,false)]]

theorem six_literal_chain :
    RelayUnion.admissible six (RelayUnion.candidate six pivot.1) = false ∧
    admissible six (RelayUnion.candidate six pivot.1) = true ∧
    advance six =
      [[(7,true),(8,true),(0,true)],[(0,false),(9,true),(3,true)],[(3,false),(10,true),(1,true)],
        [(1,false),(11,true),(12,true)],[(13,false)]] := by
  decide +kernel

theorem split_represents (ns : List Nat) (r : Clause Nat) (unique : ns.Nodup)
    (outside : ∀ l ∈ r, l.1 ∉ ns) :
    WideAuxiliary.Represents (split ns r) ns.toFinset r := by
  intro a
  constructor
  · rintro ⟨b,kept,holds⟩
    have same : r.eval b = r.eval a := SharedRelay.clause_agrees (fun l hl =>
      kept l.1 (fun inside => outside l hl (List.mem_toFinset.mp inside)))
    exact same ▸ split_sound ns r b holds
  · intro holds
    obtain ⟨b,hb,kept⟩ := split_lift ns r a unique outside holds
    exact ⟨b,fun n fresh => kept n (fun used => fresh (List.mem_toFinset.mpr used)),hb⟩

theorem wide_split_optimal {ns : List Nat} {r : Clause Nat} {g : CNF Nat} {aux : Finset Nat}
    {a : Nat → Bool} (enough : r.length ≤ ns.length + 3) (long : 3 < r.length)
    (distinct : r.Nodup) (rejects : r.eval a ≠ true)
    (width : ∀ c ∈ g, c.length ≤ 3) (equivalent : WideAuxiliary.Represents g aux r) :
    (split ns r).length ≤ g.length := by
  have lower := WideAuxiliary.CriticalCore.clause_count_lower width equivalent distinct rejects
  rw [(split_width_count ns r enough).2]
  omega

end CanonicalResidual.ProjectionWidth.RelayChain

#print axioms CanonicalResidual.ProjectionWidth.RelayChain.four_literal_chain
#print axioms CanonicalResidual.ProjectionWidth.RelayChain.six_literal_chain
#print axioms CanonicalResidual.ProjectionWidth.RelayChain.wide_split_optimal
