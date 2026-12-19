import ResidualAffineHornPrivateParity
import ResidualPaddedSelector
import ResidualAffinePropagationBarrierNative

namespace CanonicalResidual.PhaseJoin.PrivateParity.Fixture

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn)
open AffineDenialFusion (Query)
open Cofactor (Assignment)

private def source : CNF Nat := [[(0,true)],[(0,false)]]
private def rename (v : Nat) : Nat := 5*v+19

private def shuffled : Query :=
  let q := AffinePropagationBarrier.Padded.encode 6 source
  (q.1.reverse.map (fun e => ⟨(e.vars.map rename).reverse,e.rhs⟩),((q.2.relabel rename).reverse).map List.reverse)

set_option maxHeartbeats 7000000 in
theorem finds_renamed_shuffled_chains : (collapse shuffled).1.length = 2 ∧
    (collapse shuffled).1.all (fun e => decide (e.vars.length = 6)) = true ∧
    (reduce shuffled).1 = [] ∧ (reduce shuffled).2.length = 2 ∧
    (reduce shuffled).2.all (fun c => decide (c.length = 1)) = true ∧ solve shuffled = some false := by
  decide +kernel

private def signed : Query :=
  ([⟨[0,1,2],false⟩], [[(0,true),(9,true),(8,false)],[(9,true),(1,false)],[(2,false),(9,true)],[(2,false),(9,true)]])

theorem signed_multi_literal_and_duplicate_guards : (reduce signed).1 = [] ∧
    (reduce signed).2 = [[(8,false),(9,true)]] := by
  decide +kernel

private def bridge : Query :=
  ([⟨[0,4],false⟩,⟨[0,5],true⟩], [[(4,false),(9,true)],[(5,false),(9,true)]])

theorem unread_overlap_can_be_projected : eligible bridge = none ∧ (collapse bridge).1.length = 1 ∧
    (reduce bridge).1 = [] ∧ (reduce bridge).2 = [[(9,true)]] := by
  decide +kernel

private def first : Eqn := ⟨[0],true⟩
private def overlap : Query :=
  ([first,⟨[0,1],false⟩], [[(0,false),(5,true)],[(1,false),(5,false)]])

theorem shared_internal_variable_rejected : check (overlap,first) = false ∧ eligible (collapse overlap) = none := by
  decide +kernel

theorem shared_internal_variable_unsatisfiable : ¬ AffineClauseVolume.Satisfiable overlap := by
  rintro ⟨a,affine,ordinary⟩
  have zero : a 0 = true := by
    have pin := affine first (by simp [overlap])
    change a 0 + 0 = true at pin
    simpa only [add_zero] using pin
  have one : a 1 = true := by
    have eq := affine ⟨[0,1],false⟩ (by simp [overlap])
    change a 0 + (a 1 + 0) = false at eq
    rw [zero,add_zero] at eq
    cases h : a 1 <;> simp [h] at eq ⊢
  cases h : a 5 <;> simp [overlap,CNF.eval_cons,Clause.eval_cons,Literal.eval,zero,one,h] at ordinary

theorem projecting_without_scope_is_unsound : AffineClauseVolume.Satisfiable (projectRow (overlap,first)) := by
  let a : Assignment := fun v => decide (v = 5)
  have row : AffineRows.test (projectRow (overlap,first)).1 a = true := by decide +kernel
  have clause : (projectRow (overlap,first)).2.eval a = true := by decide +kernel
  exact ⟨a,(AffineRows.test_exact _ _).mp row,clause⟩

private def conflictingGuards : Query :=
  ([first],[[(0,false),(5,true)],[(0,false),(5,false)]])

theorem conflicting_guards_rejected : eligible conflictingGuards = none := by decide +kernel

private def small : Query := AffinePropagationBarrier.Padded.encode 3 source

private def raw : Cofactor.HornBlock.Query :=
  (AffinePropagationBarrier.asCNF small,XORSAT.labels small.1 ++ small.2.distinctVars)

set_option maxHeartbeats 8000000 in
theorem raw_uses_projection : solve
    (Cofactor.AffineHorn.conditionInput (Cofactor.AffineHorn.extract raw,[])) = some false := by decide +kernel

theorem raw_cnf_rejects : Cofactor.AffineHorn.evaluateCNFPrivateParity (raw,[]) = some false := by
  simp [Cofactor.AffineHorn.evaluateCNFPrivateParity,Cofactor.AffineHorn.evaluatePrivateParity,
    Cofactor.AffineHorn.solveWithPrivateParity,raw_uses_projection]

end CanonicalResidual.PhaseJoin.PrivateParity.Fixture

#print axioms CanonicalResidual.PhaseJoin.PrivateParity.Fixture.finds_renamed_shuffled_chains
#print axioms CanonicalResidual.PhaseJoin.PrivateParity.Fixture.signed_multi_literal_and_duplicate_guards
#print axioms CanonicalResidual.PhaseJoin.PrivateParity.Fixture.unread_overlap_can_be_projected
#print axioms CanonicalResidual.PhaseJoin.PrivateParity.Fixture.shared_internal_variable_unsatisfiable
#print axioms CanonicalResidual.PhaseJoin.PrivateParity.Fixture.projecting_without_scope_is_unsound
#print axioms CanonicalResidual.PhaseJoin.PrivateParity.Fixture.raw_cnf_rejects
