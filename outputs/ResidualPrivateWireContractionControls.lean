
import ResidualPrivateWireContractionSchedule
import ResidualChainPrivateOrientationWires
import ResidualLowDegreeSchedule

namespace CanonicalResidual.PrivateWireContraction.Controls

open Cslib.Logic.PL Cslib.Complexity
open ChainMatching.Resource.PrivateTickets (reduce)
open ChainMatching.Resource.PrivateTickets.MixedOrientation

private def pair : WirePair := ((20,false),(8,true))

private def relay : CNF Nat :=
  [[(6,true),(8,false)],[(8,true),(5,false),(20,true)],[(4,true),(20,false)]]

private def sharedWire : CNF Nat := relay ++ [[(20,false)]]

private def boundary (n : Nat) : Bool := n == 4 || n == 5

theorem shuffled_relay_contracts :
    valid relay pair = true ∧ prepare relay = [[(6,true),(5,false),(4,true)]] := by
  decide +kernel

theorem outside_two_name_rules :
    SingletonScope.low relay 20 = false ∧ SingletonScope.low relay 8 = false ∧
      ¬ ∃ ports, TwoTerminal.Closed relay ports (names pair) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨p,closed⟩
  have a := closed [(4,true),(20,false)] (by decide) (4,true) (by decide)
  have b := closed [(8,true),(5,false),(20,true)] (by decide) (5,false) (by decide)
  have c := closed [(6,true),(8,false)] (by decide) (6,true) (by decide)
  simp [names,pair] at a b c
  omega

theorem shared_wire_requires_guard :
    first sharedWire = none ∧ (project sharedWire pair).eval boundary = true ∧
      ¬ ∃ w : Nat → Bool, (∀ v ∉ names pair, w v = boundary v) ∧ sharedWire.eval w = true := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨w,same,model⟩
  have a : w 4 = true := same 4 (by decide)
  have b : w 5 = true := same 5 (by decide)
  have c : w 6 = false := same 6 (by decide)
  cases h8 : w 8 <;> cases h20 : w 20 <;>
    simp [sharedWire,relay,CNF.eval_cons,Clause.eval_cons,Literal.eval,a,b,c,h8,h20] at model

private def seed : CNF Nat := [[(0,true)],[(0,false)]]
private def repaired : CNF Nat := [[(0,true)],[(0,true)]]
private def quotient : CNF Nat := normalized (reduce seed)
private def repairedQuotient : CNF Nat := normalized (reduce repaired)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem actual_quotients_contract :
    quotient.length = 12 ∧ repairedQuotient.length = 12 ∧
      (prepare quotient).length = 4 ∧ (prepare repairedQuotient).length = 4 := by
  decide +kernel

theorem actual_quotient_remains_unsat : ¬ (prepare quotient).Satisfiable := by
  change ¬ (prepare (normalized (reduce seed))).Satisfiable
  rw [prepare_sat,normalized_reduce_exact]
  intro bad
  obtain ⟨w,model⟩ := bad.2
  cases h : w 0 <;> simp [seed,CNF.eval_cons,Clause.eval_cons,Literal.eval,h] at model

theorem actual_repaired_quotient_remains_sat : (prepare repairedQuotient).Satisfiable := by
  change (prepare (normalized (reduce repaired))).Satisfiable
  rw [prepare_sat,normalized_reduce_exact]
  exact ⟨by decide,fun _ => true,by decide +kernel⟩

#print axioms shuffled_relay_contracts
#print axioms outside_two_name_rules
#print axioms shared_wire_requires_guard
#print axioms actual_quotients_contract
#print axioms actual_quotient_remains_unsat
#print axioms actual_repaired_quotient_remains_sat

end CanonicalResidual.PrivateWireContraction.Controls
