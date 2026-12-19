import ResidualTernaryMixedGroups

namespace CanonicalResidual.TernaryMixedRelation

open Cslib.Logic.PL Cslib.Complexity

theorem scopes_bound (f : CNF Nat) : (scopes f).length ≤ f.length :=
  (List.length_filter_le _ _).trans ((List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _))

theorem exact_obstruction (t : Relation) : ¬ Representable t ↔
    ∃ p q, t p = false ∧ (∀ i, t (toggle p i) = true) ∧ t q = true ∧ parity q = parity p := by
  constructor
  · intro no
    have hole : BinaryHole t := Classical.not_not.mp fun absent => no ((classification t).mpr (Or.inl absent))
    obtain ⟨p,missing,neighbors⟩ := hole
    have live : ∃ q, t q = true ∧ parity q = parity p := by
      by_contra none
      apply no
      refine (classification t).mpr (Or.inr ⟨!parity p,fun q hit => ?_⟩)
      have opposite : parity q ≠ parity p := fun h => none ⟨q,hit,h⟩
      cases hp : parity p <;> cases hq : parity q <;> simp_all
    obtain ⟨q,hit,same⟩ := live
    exact ⟨p,q,missing,neighbors,hit,same⟩
  · rintro ⟨p,q,missing,neighbors,hit,same⟩
    exact hole_obstruction t missing neighbors hit same

theorem at_most_three_models (t : Table) (bound : t.length ≤ 3) : Representable t.contains := by
  by_contra no
  obtain ⟨p,q,_,neighbors,hit,same⟩ := (exact_obstruction t.contains).mp no
  have unique (p : Point) : (indices.map (toggle p)).Nodup := by
    revert p
    decide +kernel
  have extra : q ∉ indices.map (toggle p) := by
    intro present
    obtain ⟨i,_,match'⟩ := List.mem_map.mp present
    rw [← match',toggle_parity] at same
    cases h : parity p <;> simp [h] at same
  have all : q :: indices.map (toggle p) ⊆ t := by
    intro bit seen
    rcases List.mem_cons.mp seen with rfl | rest
    · exact List.contains_iff_mem.mp hit
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp rest
      exact List.contains_iff_mem.mp (neighbors i)
  have count := (List.nodup_cons.mpr ⟨extra,unique p⟩).length_le_of_subset all
  change 4 ≤ t.length at count
  omega

theorem oneMissing_obstruction (t : Relation) (p : Point)
    (only : ∀ q, t q = true ↔ q ≠ p) : ¬ Representable t := by
  have away (p : Point) (i : Coordinate) : toggle p i ≠ p := by
    revert p i
    decide +kernel
  have double (p : Point) : toggle (toggle p 0) 1 ≠ p := by
    revert p
    decide +kernel
  have same : parity (toggle (toggle p 0) 1) = parity p := by
    rw [toggle_parity,toggle_parity]
    cases parity p <;> rfl
  have miss : t p = false := Bool.eq_false_iff.mpr fun h => (only p).mp h rfl
  exact hole_obstruction t miss (fun i => (only _).mpr (away p i)) ((only _).mpr (double p)) same

namespace Examples

private def forbid (p : Point) : Clause Nat := [(0,!p.1),(1,!p.2.1),(2,!p.2.2)]

private def exactOdd : CNF Nat :=
  ([(false,false,false),(false,true,true),(true,false,true),(true,true,false)] : List Point).map forbid

private def hole : CNF Nat :=
  ([(false,false,false),(true,true,true),(true,false,true),(true,true,false)] : List Point).map forbid

private def threeOdd : CNF Nat := exactOdd ++ [forbid (true,true,true)]

private def shortens : CNF Nat := [[(0,true),(1,true),(2,true)],[(2,false),(1,true),(0,true)]]

theorem matched_mode : mode (modelTable exactOdd (0,1,2)) = some (some true) ∧
    mode (modelTable hole (0,1,2)) = none ∧ (prepare hole).2 = hole := by
  decide +kernel

theorem hole_unrepresentable : ¬ Representable (modelTable hole (0,1,2)).contains := by
  intro supposed
  have recognized := (mode_domain (modelTable hole (0,1,2))).mpr supposed
  rw [matched_mode.2.1] at recognized
  contradiction

theorem single_patch : (prepare threeOdd) = ([⟨[0,1,2],true⟩],[[(1,false),(2,false)]]) := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem raw_cases : attempt exactOdd = some true ∧ attempt threeOdd = some true ∧ attempt hole = none ∧
    attempt shortens = some true ∧ decideCNF 0 shortens = some true := by
  decide +kernel

theorem binary_only_contracts : (prepare shortens).1 = [] ∧
    (prepare shortens).2 = [[(0,true),(1,true)]] := by
  decide +kernel

set_option maxHeartbeats 2300000 in
theorem old_declines_shortens : BinaryFrameMonomials.SharedProjection.Orientation.decideCNF 0 shortens = none := by
  decide +kernel

end Examples
end CanonicalResidual.TernaryMixedRelation
