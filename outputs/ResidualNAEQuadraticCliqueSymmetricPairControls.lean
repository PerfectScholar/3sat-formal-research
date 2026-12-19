import ResidualNAEQuadraticCliqueSymmetricPairEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair

open DensePairs.SoftLock.PairBand (scaffold recover)
open Iteration (Feasible)

private def roster : List Key := [(0,1),(2,3)]

private def bothEnds (t : Int) : Energy :=
  (t,scaffold 2 roster [] ++ [((0,2),1),((1,3),1)])

private def equalMixed : Energy := (-6,[((0,1),-4),((0,2),1),((1,2),1)])

private def unevenMixed : Energy := (-6,[((0,1),-4),((0,2),1),((1,2),2)])

private def weak : Energy :=
  (-3,[((0,1),-1),((2,3),-1),((0,2),7),((1,3),7),((0,3),-7),((1,2),-7)])

theorem both_ends_control :
    recover (bothEnds (-36)) = none ∧
    recognize (bothEnds (-36)) = some (0,[((0,2),2)]) ∧
    recognize (bothEnds (-39)) = some (-3,[((0,2),2)]) := by decide

theorem mixed_control :
    recognize equalMixed = some (-2,[((0,2),2)]) ∧ recognize unevenMixed = none := by decide

theorem ignoring_load_is_unsound :
    validate (Budget.normalize weak) roster = none ∧
    Feasible weak ∧ ¬Feasible (quotient (Budget.normalize weak) roster) := by
  refine ⟨by decide,?_,?_⟩
  · let a : Nat → Bool := fun v => v == 0 || v == 3
    refine ⟨a,?_⟩
    rw [← Iteration.evalInteger_exact]
    exact_mod_cast (show Iteration.evalInteger weak.2 a ≤ weak.1 by decide)
  · change ¬ Feasible ((-1 : Int),[])
    rintro ⟨a,ha⟩
    change energyCost a [] ≤ (-1 : ℚ) at ha
    norm_num [energyCost] at ha

#eval ((recover (bothEnds (-36))).isNone, ((recognize (bothEnds (-36))).bind Iteration.terminal),
  ((recognize (bothEnds (-39))).bind Iteration.terminal),
  ((recognize equalMixed).bind Iteration.terminal), (recognize unevenMixed).isNone,
  (validate (Budget.normalize weak) roster).isNone)

#print axioms both_ends_control
#print axioms mixed_control
#print axioms ignoring_load_is_unsound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair
