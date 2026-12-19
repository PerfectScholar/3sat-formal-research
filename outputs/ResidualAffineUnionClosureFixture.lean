import ResidualAffineHornUnionClosure
import ResidualAffinePropagationBarrierNative

namespace CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.Fixture

open Cslib.Logic.PL Cslib.Complexity
open PrivateXORProjection (Loads)

private def equal (x y : Nat) : Loads :=
  ([(x,false),(y,false)],[(x,true),(y,true)],[(x,true),(y,true)])

private def either (a b : Literal Nat) : Loads := ([a],[b],[b])

private def cascade : State :=
  (([],[[(5,true),(6,true),(7,true)]]),[equal 0 1, either (0,true) (1,true),
    either (2,true) (0,false), either (3,true) (2,false), either (3,false) (2,false)])

theorem staged_activation : (step cascade).2.length = 4 ∧ (step^[2] cascade).2.length = 3 ∧
    (step^[3] cascade).2.length = 2 ∧ (step^[4] cascade).2.length = 1 ∧ (close cascade).2 = [] := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem closure_refutes_cascade : Propagation.solve cascade = none ∧ Binary.solve cascade = none ∧
    AffineUnion.solve cascade = none ∧ solve cascade = some false := by decide +kernel

private def hybrid : State :=
  (([⟨[0,1,2],false⟩],[]),[equal 0 1,either (2,true) (3,true),either (0,true) (4,true)])

set_option maxHeartbeats 4000000 in
theorem can_finish_without_all_merges : Binary.solve hybrid = none ∧ AffineUnion.solve hybrid = none ∧
    (close (Propagation.strengthen hybrid)).2.length = 1 ∧ solve hybrid = some true := by decide +kernel

private def stalled : State :=
  (([⟨[0,1,2],false⟩],[]),[either (0,false) (1,false),either (0,false) (1,true),
    either (0,true) (1,false),either (0,true) (1,true),either (2,true) (3,true)])

set_option maxHeartbeats 4000000 in
theorem wide_boundary_still_stalls : close stalled = stalled ∧ solve stalled = none := by
  have none : pick stalled = none := by decide +kernel
  have fixed : step stalled = stalled := by simp [step,none]
  exact ⟨Function.iterate_fixed fixed _,by decide +kernel⟩

theorem stalled_unsatisfiable : ¬ Satisfiable stalled := by
  rintro ⟨a,_,all⟩
  have bad00 := all (either (0,true) (1,true)) (by decide +kernel)
  have bad01 := all (either (0,true) (1,false)) (by decide +kernel)
  have bad10 := all (either (0,false) (1,true)) (by decide +kernel)
  have bad11 := all (either (0,false) (1,false)) (by decide +kernel)
  cases h₀ : a 0 <;> cases h₁ : a 1 <;>
    simp [either,PrivateXORProjection.factor,Literal.eval,h₀,h₁] at bad00 bad01 bad10 bad11

private def links (u v w : Nat) (f : Loads) : CNF Nat :=
  (f.1.map fun l => [(u,false),l]) ++ (f.2.1.map fun l => [(v,false),l]) ++ (f.2.2.map fun l => [(w,false),l])

private def mixed : AffineDenialFusion.Query :=
  ([PrivateXORProjection.row (2,3,4),PrivateXORProjection.row (5,6,7),PrivateXORProjection.row (8,9,10)],
   links 2 3 4 (equal 0 1) ++ links 5 6 7 (either (0,true) (1,true)) ++
   links 8 9 10 (either (0,false) (1,false)))

private def raw : Cofactor.HornBlock.Query :=
  (AffinePropagationBarrier.asCNF mixed,XORSAT.labels mixed.1 ++ mixed.2.distinctVars)

set_option maxHeartbeats 4000000 in
theorem raw_uses_closure : solveQuery
    (Cofactor.AffineHorn.conditionInput (Cofactor.AffineHorn.extract raw,[])) = some false := by decide +kernel

theorem raw_conflict : Cofactor.AffineHorn.evaluateCNFUnionClosure (raw,[]) = some false := by
  simp [Cofactor.AffineHorn.evaluateCNFUnionClosure,Cofactor.AffineHorn.evaluateUnionClosure,
    Cofactor.AffineHorn.solveWithUnionClosure,raw_uses_closure]

end CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.Fixture

#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.Fixture.staged_activation
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.Fixture.closure_refutes_cascade
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.Fixture.can_finish_without_all_merges
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.Fixture.wide_boundary_still_stalls
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.Fixture.stalled_unsatisfiable
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.Fixture.raw_conflict
