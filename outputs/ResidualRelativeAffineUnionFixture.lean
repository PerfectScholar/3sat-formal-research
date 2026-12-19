import ResidualAffineHornUnions

namespace CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Fixture

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open PrivateXORProjection (Loads row)
open AffineDenialFusion (Query)

private def equalityFactor (x y : Nat) : Loads :=
  ([(x,false),(y,false)],[(x,true),(y,true)],[(x,true),(y,true)])

private def odd : Equations := [⟨[0,1,2,3,4,5],true⟩]

private def factors : List Loads := [equalityFactor 0 1,equalityFactor 2 3,equalityFactor 4 5]

private def choiceConflict : State := ((odd,[]),factors)

private def pairLive (f g : Loads) : Bool := (terms f).all fun L => (terms g).all fun R =>
  XORSAT.solve (Propagation.pins L ++ Propagation.pins R ++ odd)

theorem all_choices_pairwise_compatible : pairLive (equalityFactor 0 1) (equalityFactor 2 3) = true ∧
    pairLive (equalityFactor 0 1) (equalityFactor 4 5) = true ∧
    pairLive (equalityFactor 2 3) (equalityFactor 4 5) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem older_branches_decline : Binary.solve choiceConflict = none ∧ Propagation.solve choiceConflict = none := by
  decide +kernel

theorem joint_union_refutes : solve choiceConflict = some false := by decide +kernel

theorem pairwise_compatibility_insufficient : ¬ Satisfiable choiceConflict := by
  intro yes
  have impossible := (solve_exact joint_union_refutes).mpr yes
  cases impossible

private def differentScopes : Pair := ([⟨[0,1,2],false⟩], ([(0,false),(1,false)],[(0,true),(2,true)]))

theorem different_scopes_without_containment : pair differentScopes = some [⟨[0,0],false⟩,⟨[1],false⟩] ∧
    contained differentScopes = false ∧ contained (differentScopes.1,(differentScopes.2.2,differentScopes.2.1)) = false := by
  decide +kernel

theorem crossing_not_affine : ¬ AffineRelative [] [(0,true)] [(1,true)] := by
  intro law
  have recognized := pair_complete law
  have refuses : pair ([],([(0,true)],[(1,true)])) = none := by decide +kernel
  simp only [refuses,Option.isSome_none,Bool.false_eq_true] at recognized

private def links (u v w : Nat) (f : Loads) : CNF Nat :=
  (f.1.map fun l => [(u,false),l]) ++ (f.2.1.map fun l => [(v,false),l]) ++ (f.2.2.map fun l => [(w,false),l])

private def original : Query :=
  ([row (6,7,8),row (9,10,11),row (12,13,14),⟨[0,1,15],false⟩,⟨[2,3,16],false⟩,
    ⟨[4,5,17],false⟩,⟨[15,16,17],true⟩],
   links 6 7 8 (equalityFactor 0 1) ++ links 9 10 11 (equalityFactor 2 3) ++ links 12 13 14 (equalityFactor 4 5))

set_option maxHeartbeats 4000000 in
theorem on_private_blocks : solveQuery original = some false := by decide +kernel

end CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Fixture

#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Fixture.all_choices_pairwise_compatible
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Fixture.older_branches_decline
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Fixture.pairwise_compatibility_insufficient
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Fixture.different_scopes_without_containment
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Fixture.crossing_not_affine
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Fixture.on_private_blocks
