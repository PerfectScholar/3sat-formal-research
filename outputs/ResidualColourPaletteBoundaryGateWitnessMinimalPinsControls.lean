import ResidualColourPaletteBoundaryGateWitnessMinimalPinsSolver
import ResidualColourPaletteBoundaryGateWitnessSaturationBarrier

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open Support (Scope)

set_option maxRecDepth 6500
set_option maxHeartbeats 1100000

def left : Clause Nat := [(0,true),(1,true),(2,true)]
def right : Clause Nat := [(3,true),(4,true),(5,true)]
def third : Clause Nat := [(6,true),(7,true),(8,true)]

def source (clash : Bool) : CNF Nat :=
  [left,right,third] ++ if clash then [[(2,false),(5,false)]] else []

def scope (clash : Bool) : Scope := Roots.preparedScope (WitnessSplit.prepare (source clash))

def query (clash : Bool) := (build (binary (scope clash)),(scope clash).2.zipIdx.map demand)
def leftDemand : Clause Nat := demand (left,0)
def rightDemand : Clause Nat := demand (right,1)
def thirdDemand : Clause Nat := demand (third,2)
def demands : CNF Nat := [leftDemand,rightDemand,thirdDemand]
def chosen : Clause Nat := [(5,true),(11,true),(17,true)]

theorem scope_rows (clash : Bool) : (scope clash).2 = [left,right,third] := by
  cases clash <;> decide +kernel

private theorem query_rows (clash : Bool) : (query clash).2 = demands := by
  change (scope clash).2.zipIdx.map demand = _
  rw [scope_rows]
  rfl

private theorem within (clash : Bool) :
    ∀ r ∈ demands, ∀ l ∈ r, ∀ m ∈ r, conflict ((query clash).1,l,m) = false := by
  cases clash <;> decide +kernel

theorem frozen (clash : Bool) : closedCatalog (query clash) = demands := by
  rw [← query_rows clash]
  apply Saturation.Barrier.disjoint_triples_fixed
  · rw [query_rows]
    decide
  · rw [query_rows]
    intro u hu v hv apart
    apply List.disjoint_left.mpr
    exact (by decide : ∀ u ∈ demands, ∀ v ∈ demands, u ≠ v → ∀ l ∈ u, l ∉ v) u hu v hv apart
  · rw [query_rows]
    exact within clash

theorem chosen_pins : pick demands = chosen := by decide

theorem paired_control (clash : Bool) :
    clashes ((query clash).1,chosen) = clash := by
  cases clash <;> decide +kernel

attribute [local irreducible] closedCatalog pick clashes

theorem probe_outcome (clash : Bool) : probe (scope clash) = if clash then none else some true := by
  change check ((query clash).1,closedCatalog (query clash)) = _
  rw [frozen]
  have noEmpty : demands.contains [] = false := by decide
  simp only [check,noEmpty,Bool.false_eq_true,ite_false,chosen_pins,paired_control]

theorem blocked_has_width_four :
    privateRow ((demands,chosen),(5,true)) = some leftDemand ∧
    privateRow ((demands,chosen),(11,true)) = some rightDemand ∧
    conflict ((query true).1,(5,true),(11,true)) = true ∧
    (resolvent ((leftDemand,rightDemand),(5,true),(11,true))).length = 4 := by
  refine ⟨by decide,by decide,by decide +kernel,by decide⟩

theorem both_satisfiable (clash : Bool) : (source clash).Satisfiable := by
  cases clash <;> exact ⟨fun n => n == 0 || n == 3 || n == 6,by decide +kernel⟩

theorem actual_entry : run (source false) = some true := by
  have open_ : (WitnessSplit.prepare (source false)).1 = false := by decide +kernel
  have success : checkRows (cache (Latent.openFrame (Roots.preparedScope (WitnessSplit.prepare (source false))))) =
      some true := probe_outcome false
  simp [run,attempt,open_,solve,success]

theorem signed_implication_refutes :
    evaluate (build [[(0,false),(1,true)]], [[(0,true)],[(1,false)]]) = some false := by
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Controls