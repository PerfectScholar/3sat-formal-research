import ResidualAffineCoverSlackClosureAgenda

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual
open PhaseJoin
open AffineDenialOrbit.Aligned
open CanonicalResidual.AffinePrivateDenialPair

def query (f : CNF Nat) : AffineCoverLeaf.Query := ([],f.map AffineClauseVolume.deny)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000

def cycleClause (phase : Bool) (i j : Nat) : Clause Nat := [(0,!phase),(i+1,true),(j+1,false)]

def ring (mixed : Bool) (n : Nat) : CNF Nat :=
  (List.range n).flatMap fun i =>
    [cycleClause (mixed && i == 0) i ((i+1)%n),cycleClause false i ((i+2)%n)]

theorem ring_satisfiable (mixed : Bool) (n : Nat) : (ring mixed n).Satisfiable := by
  refine ⟨fun _ => false,?_⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro d hd
  obtain ⟨i,_,choices⟩ := List.mem_flatMap.mp hd
  rcases List.mem_cons.mp choices with rfl | singleton
  · simp [cycleClause,Clause.eval_cons]
  · obtain rfl := List.mem_singleton.mp singleton
    simp [cycleClause,Clause.eval_cons]

/-- info: (false, none, 0, some true) -/
#guard_msgs in
#eval let q := query (ring false 9)
      ((AffineDenialOrbit.pick (AffineDenialOrbit.plan q) (AffineDenialOrbit.start q).2).isSome,
       AffineCoverSlackHull.Closure.solveReduced q,
       (reducedFast q).2.length, batchVerdict q)
/-- info: (false, none, 18, none) -/
#guard_msgs in
#eval let q := query (ring true 9)
      ((AffineDenialOrbit.pick (AffineDenialOrbit.plan q) (AffineDenialOrbit.start q).2).isSome,
       AffineCoverSlackHull.Closure.solveReduced q,
       (reducedFast q).2.length, batchVerdict q)


/-- info: some true -/
#guard_msgs in
#eval SlackClosureExit.cover (ring false 9,[])
