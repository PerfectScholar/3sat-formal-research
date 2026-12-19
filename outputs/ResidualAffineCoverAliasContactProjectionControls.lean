import ResidualAffineCoverAliasContactProjectionCoverage
import ResidualAffineCoverAliasContactClosureBarrier

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Projection.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits (base)

set_option maxRecDepth 9500
set_option maxHeartbeats 1100000

private def binarySeed : CNF Nat := [[(3,true),(4,true)],[(5,true),(6,true)]]

private def cuts : CNF Nat :=
  [[(3,false),(5,false)],[(3,false),(6,false)],[(4,false),(5,false)],[(4,false),(6,false)]]

def fixture : CNF Nat :=
  [[(0,true),(3,true),(4,true)],[(1,true),(5,true),(6,true)]] ++
    cuts.flatMap fun r => [(2,false) :: r,(2,true) :: r]

private def pair : Projection.Pair := ((0,false),(1,false))

private def twoPins : Clause Nat := [pair.1,pair.2]

private theorem both_restrictions (b : Bool) :
    fixture.restrictList (twoPins ++ [(2,b)]) = binarySeed ++ cuts := by
  cases b <;> decide +kernel

private theorem seed_conflict : ¬ (binarySeed ++ cuts).Satisfiable := by
  rintro ⟨a,valid⟩
  simp only [binarySeed,cuts,List.cons_append,List.nil_append,CNF.eval_cons,Bool.and_eq_true] at valid
  cases h3 : a 3 <;> cases h4 : a 4 <;> cases h5 : a 5 <;> cases h6 : a 6 <;>
    simp [Clause.eval_cons,Literal.eval,h3,h4,h5,h6] at valid

private theorem strict_trial (b : Bool) : trial (fixture,twoPins ++ [(2,b)]) = true := by
  have short : ∀ r ∈ binarySeed ++ cuts,(r : Clause Nat).length ≤ 2 := by decide +kernel
  have width : ∀ r ∈ quotient (fixture.restrictList (twoPins ++ [(2,b)])),r.length ≤ 2 := by
    rw [both_restrictions]
    exact quotient_binary_of_fixed (fun r hr => Or.inl (short r hr))
  exact (trial_exact_of_one_binary width).mpr (by rw [both_restrictions]; exact seed_conflict)

theorem direct_pair_open : trial (fixture,twoPins) = false := by
  have normal : Normalized (fixture.restrictList twoPins) := by unfold Normalized; decide +kernel
  have frame : base (fixture.restrictList twoPins) = binarySeed := by decide +kernel
  have leaves : PrivateEnds (fixture.restrictList twoPins) := by
    unfold PrivateEnds Own
    rw [frame]
    decide +kernel
  exact private_frame_trial normal leaves

theorem learns_strict_pair : denial pair ∈ project fixture := by
  have names : Uses fixture (0,1,2) := by unfold Uses; decide +kernel
  exact (project_exact fixture pair).mpr ⟨2,names,by decide,strict_trial false,strict_trial true⟩

theorem strict_pair_on_satisfiable_input :
    fixture.Satisfiable ∧ trial (fixture,twoPins) = false ∧ denial pair ∈ project fixture := by
  refine ⟨⟨fun v => v == 0 || v == 5,by decide +kernel⟩,direct_pair_open,learns_strict_pair⟩

def relaxed : CNF Nat := fixture.dropLast

theorem single_branch_omission :
    relaxed.Satisfiable ∧ denial pair ∉ project relaxed := by
  let witness := fun v : Nat => v == 4 || v == 6
  have valid : relaxed.eval witness = true := by decide +kernel
  refine ⟨⟨witness,valid⟩,fun present => ?_⟩
  have forced := denial_sound present valid
  have fails : (denial pair).eval witness = false := by decide +kernel
  exact Bool.false_ne_true (fails.symm.trans forced)

private def cube : CNF Nat := (signed (0,1,2)).map fun t => [t.1,t.2.1,t.2.2]

theorem complete_scope_old_open_new_reject :
    trial (Closure.close cube,[]) = false ∧ rejectAfterClose cube = true := by
  have simple : Closure.Simple cube := by unfold Closure.Simple; decide +kernel
  refine ⟨Closure.saturated_zero_pin_trial_open simple,complete_scope_rejectAfterClose
    (by decide : (0 : Nat) ≠ 1) (by decide : (0 : Nat) ≠ 2) (by decide : (1 : Nat) ≠ 2) ?_⟩
  intro a b c
  refine ⟨[(0,a),(1,b),(2,c)],?_,List.Perm.refl _⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Projection.Controls
