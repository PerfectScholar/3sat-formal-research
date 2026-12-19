import ResidualAffineCoverAliasQuietCofactorTriangle
import ResidualLinearTwoPinRingControls
import ResidualAffineCoverAliasRelayBatch
import ResidualTwoRowBinaryTwinsBarrier

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.Controls

open Cslib Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 20000
set_option maxHeartbeats 4200000

private abbrev ring := LinearTwoPinMinimum.Ring.ring
private abbrev fixture := LinearTwoPinMinimum.Ring.Controls.fixture
private abbrev tail := LinearTwoPinMinimum.Ring.Controls.tail
private abbrev pins := LinearTwoPinMinimum.Ring.Controls.pins

theorem raw_fold_declines (flipped : Bool) : Relay.Batch.attempt (fixture flipped) = none := by
  have distinct := Twin.BinaryConsequences.linear_distinct
    (LinearTwoPinMinimum.Ring.Controls.fixtures_linear flipped)
  rw [Relay.Batch.attempt,Twin.BinaryConsequences.fold_fixed_of_distinct distinct]
  cases flipped <;> decide +kernel

def ringFirst (flipped : Bool) : CNF Nat :=
  if flipped then [[(2,true)]] else [[(2,true)],[(2,false)]]

def ringFinal (flipped : Bool) : CNF Nat := if flipped then [] else [[]]

private def ringTable : Backbone.Table :=
  (List.range 6).map fun i => (i+2,(none,(2,true)))

private theorem false_ring_table : table (ring 6 ++ tail false) = ringTable := by
  let low := GuardImplicationTable.build (ring 6)
  let names : List Nat := [2,3,4,5,6,7]
  have core : SourceTorso.binaryRows (ring 6 ++ tail false) = ring 6 := by decide +kernel
  have listed : ordered (ring 6 ++ tail false) = names := by decide +kernel
  have thin : ∀ r ∈ ring 6,r.length ≤ 2 := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact le_rfl
  have unforced (x : Nat) (b : Bool) : clauseCheck low [(x,b)] = false := by
    apply Bool.eq_false_iff.mpr
    intro claims
    have each := (clauseCheck_exact thin [(x,b)] (Nat.le_succ 1)).mp claims
      (fun _ => !b) (LinearTwoPinMinimum.Ring.ring_constant 6 (!b))
    cases b <;> simp [Clause.eval_cons,Literal.eval] at each
  have chooseAt (v : Nat) (lower : 2 ≤ v) (upper : v < 8) :
      Backbone.choose ((low,names),v) = (none,(2,true)) := by
    obtain ⟨i,hi,rfl⟩ : ∃ i < 6,v = i+2 := ⟨v-2,by omega,by omega⟩
    have agrees : Backbone.related low (i+2) (2,true) = true :=
      (Backbone.related_exact thin (i+2) (2,true)).mpr
        (fun a model => by simpa [Literal.eval] using LinearTwoPinMinimum.Ring.ring_uniform model hi)
    have eligible : Backbone.equivalent low (i+2) 2 = true := by
      simp [Backbone.equivalent,agrees]
    unfold Backbone.choose
    change (if clauseCheck low [(i+2,true)] then (some true,(i+2,true))
      else if clauseCheck low [(i+2,false)] then (some false,(i+2,true))
      else (none,Backbone.representative ((low,names),i+2))) = (none,(2,true))
    rw [unforced,unforced]
    simp [Backbone.representative,names,eligible,agrees]
  unfold table scope Backbone.entries
  rw [core,listed]
  change names.map (fun x => (x,Backbone.choose ((low,names),x))) = ringTable
  calc
    _ = names.map (fun x => (x,(none,(2,true)))) := by
      apply List.map_congr_left
      intro v used
      have bounded : 2 ≤ v ∧ v < 8 := by simp [names] at used; omega
      exact congrArg (fun datum : Backbone.Datum => (v,datum)) (chooseAt v bounded.1 bounded.2)
    _ = _ := rfl

private theorem common_ring_table (flipped : Bool) : table (ring 6 ++ tail flipped) = ringTable := by
  have core : SourceTorso.binaryRows (ring 6 ++ tail flipped) =
      SourceTorso.binaryRows (ring 6 ++ tail false) := by cases flipped <;> decide +kernel
  have order : ordered (ring 6 ++ tail flipped) = ordered (ring 6 ++ tail false) := by
    cases flipped <;> decide +kernel
  unfold table scope
  rw [core,order]
  exact false_ring_table

theorem ring_first (flipped : Bool) : quotient (ring 6 ++ tail flipped) = ringFirst flipped := by
  rw [quotient,common_ring_table]
  cases flipped <;> decide +kernel

theorem ring_second (flipped : Bool) : quotient (ringFirst flipped) = ringFinal flipped := by
  cases flipped <;> decide +kernel

private theorem ring_final_fixed (flipped : Bool) : Fixed (ringFinal flipped) := by
  change quotient (ringFinal flipped) = ringFinal flipped
  cases flipped <;> decide +kernel

theorem paired_trial (flipped : Bool) : trial (fixture flipped,pins) = !flipped := by
  have two : quotient^[2] (ring 6 ++ tail flipped) = ringFinal flipped := by
    change quotient (quotient (ring 6 ++ tail flipped)) = _
    rw [ring_first,ring_second]
  have quota : LinearFuel.quota (ring 6 ++ tail flipped) = 5 + 2 := by
    cases flipped <;> decide
  have closed : LinearFuel.close (ring 6 ++ tail flipped) = ringFinal flipped := by
    rw [LinearFuel.close,(rounds _ _).2,quota,Function.iterate_add_apply,two,
      iterate_of_fixed (ring_final_fixed flipped)]
  change (!TwoSAT.solve (SourceTorso.binaryRows (LinearFuel.close ((fixture flipped).restrictList pins)))) = !flipped
  rw [LinearTwoPinMinimum.Ring.Controls.fixture_pins,closed]
  cases flipped <;> decide +kernel

theorem binary_before_is_live (flipped : Bool) :
    (SourceTorso.binaryRows ((fixture flipped).restrictList pins)).Satisfiable :=
  LinearTwoPinMinimum.Ring.Controls.binary_background_open flipped

theorem binary_consequence (a : Nat → Bool) (model : (fixture false).eval a = true) :
    Clause.eval a [(0,true),(1,true)] = true := by
  apply learned_pair (by decide : (0 : Nat) ≠ 1) (a := false) (b := false) _ model
  exact paired_trial false

private def quietInput : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(2,false),(3,true),(4,true)],[(0,true),(5,true),(6,true)]]

private def quietRaw : CNF Nat := quietInput.restrictList [(0,false),(1,false)]

private def quietAfter : CNF Nat := [[(3,true),(4,true)],[(5,true),(6,true)]]

theorem quiet_unit_then_fixed : quotient quietRaw = quietAfter ∧ Fixed quietAfter := by
  constructor
  · decide +kernel
  · change quotient quietAfter = quietAfter
    decide +kernel

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.Controls
