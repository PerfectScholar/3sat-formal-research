import ResidualOppositeBinaryBalanceNative
import ResidualNAEClosureFixtures

namespace CanonicalResidual.OppositeBinaryBalance.Controls

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.NAE (fano)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def cycle : Bank := ([(4,5),(6,7)],[(4,6),(5,7)])

def opened : Bank := (cycle.1,[(4,6)])

def combined : Bank := (cycle.1 ++ [(20,21)],cycle.2 ++ [(21,22)])

theorem cycle_closed : Closed cycle := by unfold Closed; decide +kernel

theorem opened_empty : close opened = ([],[]) := by decide +kernel

theorem combined_keeps_cycle : close combined = cycle := by decide +kernel

theorem opened_has_slack : ∃ a : Assignment,(clauses opened).eval a = true ∧
    a 4 = true ∧ a 5 = true := by
  refine ⟨fun v => (v == 4) || (v == 5) || (v == 7),?_⟩
  decide +kernel

theorem cycle_two_phases :
    ∃ a b : Assignment,(clauses cycle).eval a = true ∧ (clauses cycle).eval b = true ∧
      a 4 = false ∧ b 4 = true := by
  let a : Assignment := fun v => (v == 5) || (v == 6)
  have live : (clauses cycle).eval a = true := by decide +kernel
  have on := (parity_exact cycle_closed a).mpr live
  have other := phase_flip on 4
  refine ⟨a,flipComponent cycle 4 a,live,(parity_exact cycle_closed _).mp other.1,rfl,?_⟩
  exact other.2

theorem every_cycle_name_tied_to_root (v : Nat)
    (which : v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) {a b : Assignment}
    (left : (clauses cycle).eval a = true) (right : (clauses cycle).eval b = true)
    (same : a 4 = b 4) : a v = b v := by
  rcases which with rfl | rfl | rfl | rfl
  · exact same
  · exact phase_determined ((parity_exact cycle_closed a).mpr left)
      ((parity_exact cycle_closed b).mpr right) (.single (by simp [Adjacent,cycle])) same
  · exact phase_determined ((parity_exact cycle_closed a).mpr left)
      ((parity_exact cycle_closed b).mpr right) (.single (by simp [Adjacent,cycle])) same
  · have path : Connected cycle 4 7 := by
      have first : Connected cycle 4 5 := .single (by simp [Adjacent,cycle])
      exact first.tail (by simp [Adjacent,cycle])
    exact phase_determined ((parity_exact cycle_closed a).mpr left)
      ((parity_exact cycle_closed b).mpr right) path same

def fanoQuery : Query := ([],fano)

theorem fano_exposes_cycle :
    close (collect ((fano.restrict 1 false).restrict 2 true)) = cycle := by
  decide +kernel

theorem fano_keeps_four :
    (pairSlice fanoQuery (1,2) false true).2.length = 4 := by
  decide +kernel

theorem fano_normalizes_to_binary :
    (MinimumClause.normalize (RankOneClosure.close (pairSlice fanoQuery (1,2) false true))).2.map
      List.length = [2,2,2,2] := by
  decide +kernel

theorem fano_before_rebuilding_implications :
    Cslib.Complexity.XORSAT.solve
      (RankOneClosure.close (MinimumClause.normalize (RankOneClosure.close
        (pairSlice fanoQuery (1,2) false true)))).1 = true := by
  decide +kernel

def repaired : CNF Nat := fano.erase [(3,true),(4,true),(7,true)]

theorem repaired_same_chart :
    (pairSlice ([],repaired) (1,2) false true).1 = (pairSlice fanoQuery (1,2) false true).1 := by
  decide +kernel

theorem repaired_phase_live : phaseImpossible ([],repaired) (1,2) false true = false := by
  let a : Assignment := fun v => (v == 2) || (v == 5) || (v == 6)
  have model : AffineUnitPropagation.Holds (([] : Equations),repaired) a := by
    constructor
    · simp [AffineSystem.Holds]
    · decide +kernel
  apply Bool.eq_false_iff.mpr
  intro bad
  exact phaseImpossible_sound bad model (by rfl) (by rfl)

theorem fano_opposite_phase_refuted : phaseImpossible fanoQuery (1,2) false true = true := by
  decide +kernel

theorem fano_other_opposite_phase_refuted : phaseImpossible fanoQuery (1,2) true false = true := by
  decide +kernel

end CanonicalResidual.OppositeBinaryBalance.Controls
