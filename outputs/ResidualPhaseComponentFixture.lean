import ResidualPhaseComponentDecision
import ResidualPhaseOneBitFixture

/-! Exercise actual binary components, repeated types, and width-four rejection. -/
namespace CanonicalResidual.PhaseProfiles.ComponentPair

open Cslib.Logic.PL

private def wires : CNF Nat :=
  (List.range 6).map fun i => [(2+2*i,false),(3+2*i,false)]

private def positive : PairProjection.Input :=
  ([(1,false)] :: wires.flatMap (fun r => [(0,false) :: r,(0,true) :: r]),(0,1))

private theorem positive_phases :
    PairProjection.phase positive false false = wires ∧
    PairProjection.phase positive false true = [] :: wires ∧
    PairProjection.phase positive true false = wires ∧
    PairProjection.phase positive true true = [] :: wires := by decide

private theorem positive_exact (a : Nat → Bool) :
    (PairProjection.localProjection positive).eval a = true ↔ wires.eval a = true := by
  obtain ⟨ff,ft,tf,tt⟩ := positive_phases
  simp [PairProjection.localProjection,PairProjection.disjoin_eval,ff,ft,tf,tt,
    CNF.eval_cons,Clause.eval_nil]

theorem accepts_six_binary_components : check 2 positive = some true := by
  apply (check_spec ((ready_iff 2 positive).mp (by decide))).mpr
  refine ⟨wires,?_,fun a => (positive_exact a).symm⟩
  intro r hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  simp

theorem refuses_six_at_one : check 1 positive = none :=
  check_ineligible (fun h => Bool.false_ne_true ((show ready 1 positive = false by decide).symm.trans
    ((ready_iff 1 positive).mpr h)))

theorem six_component_clipping :
    (unionRows positive).distinctVars.length = 12 ∧ (codes 2 positive).length = 7 ∧
      (clipTypes 4 (codes 2 positive)).length = 5 := by decide +kernel

private def negative : PairProjection.Input :=
  ([[(0,true),(1,true),(2,false)],[(0,true),(1,false),(3,false)],
    [(0,false),(4,false),(5,false)]],(0,1))

private theorem negative_phases :
    PairProjection.phase negative false false = [[(2,false)]] ∧
    PairProjection.phase negative false true = [[(3,false)]] ∧
    PairProjection.phase negative true false = [[(4,false),(5,false)]] ∧
    PairProjection.phase negative true true = [[(4,false),(5,false)]] := by decide

private theorem negative_exact (a : Nat → Bool) :
    (PairProjection.localProjection negative).eval a = true ↔
      ∃ v ∈ ({2,3,4,5} : Finset Nat), a v = false := by
  obtain ⟨ff,ft,tf,tt⟩ := negative_phases
  simp [PairProjection.localProjection,PairProjection.disjoin_eval,ff,ft,tf,tt,
    CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,Finset.mem_insert,or_assoc]

theorem negative_requires_four :
    ¬ WidthRepresentable 3 (fun a => (PairProjection.localProjection negative).eval a = true) :=
  PhaseProfileBudget.four_names_require_four _ negative_exact

theorem rejects_width_four_with_binary_component : check 2 negative = some false := by
  have yes : ready 2 negative = true := by decide
  have noTrue := (check_spec ((ready_iff 2 negative).mp yes)).not.mpr negative_requires_four
  rw [check,ite_eq_left yes] at noTrue ⊢
  exact congrArg some (Bool.eq_false_iff.mpr fun h => noTrue (congrArg some h))

end CanonicalResidual.PhaseProfiles.ComponentPair

#print axioms CanonicalResidual.PhaseProfiles.ComponentPair.accepts_six_binary_components
#print axioms CanonicalResidual.PhaseProfiles.ComponentPair.six_component_clipping
#print axioms CanonicalResidual.PhaseProfiles.ComponentPair.rejects_width_four_with_binary_component
