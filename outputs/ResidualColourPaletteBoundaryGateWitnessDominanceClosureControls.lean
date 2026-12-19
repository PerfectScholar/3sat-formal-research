import ResidualColourPaletteBoundaryGateWitnessDominanceClosureSolver

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Closure.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open Support (Scope)

set_option maxRecDepth 6500
set_option maxHeartbeats 1550000

def rowA : Clause Nat := [(0,true),(1,true),(2,true)]
def rowB : Clause Nat := [(3,true),(4,true),(5,true)]
def rowC : Clause Nat := [(6,true),(7,true),(8,true)]

def source : CNF Nat :=
  [rowA,rowB,rowC,[(0,false),(3,false)],[(1,false),(4,false)],[(2,false),(6,false)]]

def scope : Scope := Roots.preparedScope (WitnessSplit.prepare source)

def query := (build (binary scope),scope.2.zipIdx.map demand)

def originalRows : CNF Nat := [[(1,true),(3,true),(5,true)],[(7,true),(9,true),(11,true)],
  [(13,true),(15,true),(17,true)]]

def firstRows : CNF Nat := [[(1,true),(3,true),(5,true)],[(11,true)],[(15,true)]]
def secondRows : CNF Nat := [[(1,true)],[(11,true)],[(15,true)]]

theorem input_rows : query.2 = originalRows := by decide +kernel

theorem one_round_rows : step query.1 query.2 = firstRows := by
  rw [input_rows]
  decide +kernel

theorem two_round_rows : step query.1 (step query.1 query.2) = secondRows := by
  rw [one_round_rows]
  decide +kernel

theorem one_round_declines :
    Dominance.tryDominance (Exchange.attach (Latent.openFrame scope)) = none := by
  change Exchange.binaryAnswer (binary scope,step query.1 query.2) = none
  rw [one_round_rows]
  rfl

private theorem first_tick :
    tick (query.1,true) (initial true query.2) = (firstRows,false) := by
  have notYet : shortTest query.2 = false := by rw [input_rows]; decide
  have moved : (firstRows == query.2) = false := by rw [input_rows]; decide
  have stillWide : shortTest firstRows = false := by decide
  simp only [tick,initial,notYet,Bool.true_and,Bool.false_eq_true,ite_false,
    one_round_rows,moved,stillWide,Bool.false_or]

theorem binary_after_two_ticks :
    ((tick (query.1,true))^[2] (initial true query.2)) = (secondRows,true) := by
  have short : shortTest secondRows = true := by decide
  have next : step query.1 firstRows = secondRows := one_round_rows ▸ two_round_rows
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_zero_apply,first_tick]
  simp only [tick,Bool.false_eq_true,ite_false,next,short,Bool.true_and,Bool.or_true]

theorem stops_at_second : reduce query = secondRows := by
  have enough : 2 ≤ alphabetCount query.2+1 := by rw [input_rows]; decide
  have fuel : alphabetCount query.2+1 = (alphabetCount query.2+1-2)+2 := by omega
  have halted : tick (query.1,true) (secondRows,true) = (secondRows,true) := rfl
  unfold reduce execute
  rw [fuel,Function.iterate_add_apply,binary_after_two_ticks,Function.iterate_fixed halted]

theorem source_satisfiable : source.Satisfiable :=
  ⟨fun v => v == 0 || v == 5 || v == 7,by decide +kernel⟩

theorem actual_entry : Closure.run source = some true := by
  have binaryReady : (tryClosure (Exchange.attach (Latent.openFrame scope))).isSome = true := by
    apply (Dominance.binaryAnswer_available _ _).mpr
    change Short (reduce query)
    rw [stops_at_second]
    decide
  obtain ⟨answer,found⟩ := Option.isSome_iff_exists.mp binaryReady
  have live : (WitnessSplit.prepare source).1 = false := by decide +kernel
  have actual : Closure.run source = some answer := by
    have atScope : tryClosure
        (Exchange.attach (Latent.openFrame (Roots.preparedScope (WitnessSplit.prepare source)))) = some answer := found
    simp [Closure.run,attempt,live,solve,atScope]
  have yes := (run_exact actual).mpr source_satisfiable
  rwa [yes] at actual

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Closure.Controls