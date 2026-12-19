import ResidualAffineHornFactored

namespace CanonicalResidual.PhaseJoin.SharedXORFactors.Fixture

open Cslib.Logic.PL Cslib.Complexity
open AffineDenialFusion (Query)
open AffineRows (Eqn)
open PrivateXORProjection (Loads row)

private def guardRows (t : Nat) (ls : Clause Nat) : CNF Nat := ls.map fun l => [(t,false),l]

private def blockLinks (start : Nat) (f : Loads) : CNF Nat :=
  guardRows start f.1 ++ guardRows (start+1) f.2.1 ++ guardRows (start+2) f.2.2

private def positive : Loads := ([(6,true),(7,true)],[(6,true),(8,true)],[(6,true),(9,true)])
private def negative : Loads := ([(6,false),(10,true)],[(6,false),(11,true)],[(6,false),(12,true)])

def sharedConflict : Query := ([row (0,1,2),row (3,4,5)],blockLinks 0 positive ++ blockLinks 3 negative)

theorem keeps_two_factors : normalize sharedConflict = (([],[]),[negative,positive]) := rfl

theorem each_block_would_grow : PrivateXORProjection.tryBounded sharedConflict = none ∧
    PrivateXORProjection.tryBounded ([row (3,4,5)],blockLinks 3 negative) = none := by decide +kernel

theorem all_terms_live : (terms positive).all (fun t => XORSAT.solve (Propagation.pins t)) = true ∧
    (terms negative).all (fun t => XORSAT.solve (Propagation.pins t)) = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem decides_shared_conflict : Propagation.solveQuery sharedConflict = some false := by
  unfold Propagation.solveQuery
  rw [keeps_two_factors]
  decide +kernel

private def source : Cofactor.HornBlock.Query :=
  (AffineCertificate.rows (0,1,2,true) ++ AffineCertificate.rows (3,4,5,true) ++ sharedConflict.2,List.range 13)

set_option maxHeartbeats 5000000 in
theorem raw_uses_new_branch : Propagation.solveQuery
    (Cofactor.AffineHorn.conditionInput (Cofactor.AffineHorn.extract source,[])) = some false := by
  decide +kernel

theorem raw_refutes : Cofactor.AffineHorn.evaluateCNFFactored (source,[]) = some false := by
  simp [Cofactor.AffineHorn.evaluateCNFFactored,Cofactor.AffineHorn.evaluateFactored,
    Cofactor.AffineHorn.solveWithFactored,raw_uses_new_branch]

private def secondStage : State := (([],[]),[positive,
  ([(6,false),(10,true)],[(6,false),(11,true)],[(13,true),(12,true)])])

def ctx : Propagation.Context := (secondStage,Propagation.pool secondStage)

theorem needs_second_round :
    (Propagation.active ctx ((Propagation.advance ctx)^[1] ctx.2)).contains ⟨[13],true⟩ = false ∧
    (Propagation.active ctx ((Propagation.advance ctx)^[2] ctx.2)).contains ⟨[13],true⟩ = true := by decide +kernel

private def usesNext : Clause Nat := [(3,false),(4,false),(5,false)]
private def usesNextFactor : Loads := (usesNext,usesNext,usesNext)
def touching : Query := ([row (0,1,2),row (3,4,5)],blockLinks 0 usesNextFactor)

private theorem touching_normal : normalize touching = (([row (3,4,5)],[]),[usesNextFactor]) := rfl

theorem scope_guard_is_necessary :
    PrivateXORProjection.check (normalize touching).1 = true ∧ enabled (normalize touching) = false ∧
      Satisfiable (project (normalize touching)) ∧ ¬ AffineClauseVolume.Satisfiable touching := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_⟩
  · rw [touching_normal]
    exact ⟨fun _ => false,by
      simp [Holds,AffineUnitPropagation.Holds,project,PrivateXORProjection.factored,
        PrivateXORProjection.hidden,PrivateXORProjection.headRow,PrivateXORProjection.frame,
        PrivateXORProjection.exterior,PrivateXORProjection.loads,PrivateXORProjection.load,
        PrivateXORProjection.factor,usesNextFactor,usesNext,Literal.eval,row,PrivateXORProjection.names,
        AffineSystem.Holds]⟩
  · intro sat
    have model := (normalize_sat touching).mpr sat
    rw [touching_normal] at model
    obtain ⟨a,ha,all⟩ := model
    have off : a 3 = false ∧ a 4 = false ∧ a 5 = false := by
      simpa [usesNextFactor,usesNext,PrivateXORProjection.factor,Literal.eval] using all usesNextFactor List.mem_cons_self
    have parity := ha.1 (row (3,4,5)) List.mem_cons_self
    simp [row,PrivateXORProjection.names,AffineEquation.Holds,Bool.add_eq_xor,off.1,off.2.1,off.2.2] at parity

private def binaryFactor (a b : Literal Nat) : Loads := ([a],[b],[b])

def stalled : State := (([],[]),[binaryFactor (0,true) (1,true),binaryFactor (0,false) (1,true),
  binaryFactor (0,true) (1,false),binaryFactor (0,false) (1,false)])

theorem unsat_stalls : Propagation.strengthen stalled = stalled ∧ Propagation.solve stalled = none ∧
    ¬ Satisfiable stalled := by
  refine ⟨rfl,by decide +kernel,?_⟩
  rintro ⟨a,_,verify⟩
  have all : ∀ f ∈ stalled.2, PrivateXORProjection.factor f a = true := verify
  cases x : a 0 <;> cases y : a 1 <;> simp [stalled,binaryFactor,PrivateXORProjection.factor,Literal.eval,x,y] at all

end CanonicalResidual.PhaseJoin.SharedXORFactors.Fixture

#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Fixture.decides_shared_conflict
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Fixture.raw_refutes
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Fixture.needs_second_round
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Fixture.scope_guard_is_necessary
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Fixture.unsat_stalls
