import ResidualColourBalancedPortStack

namespace CanonicalResidual.ColourApexFold.BalancedPort.Controls

open TwoPortProjection.Discovery (Region)

def cycle : Graph := ([0,1,2,3],[(0,1),(1,2),(2,3),(0,3)])

def cycleCut : Region := ((0,2),[1])

theorem cycle_selects : locate cycle = some cycleCut := by decide +kernel

private theorem cycle_same_terminal : locate (regionGraph cycle cycleCut true) = none := by decide +kernel

private theorem cycle_diff_terminal : locate (regionGraph cycle cycleCut false) = none := by decide +kernel

private def reducedCycle : Graph := ([0,2,3],[(0,3),(2,3)])

private theorem cycle_reduced :
    TwoPortProjection.rewrite cycle cycleCut.1 cycleCut.2 true true = some reducedCycle := by decide +kernel

private theorem cycle_after_terminal : locate reducedCycle = none := by decide +kernel

private abbrev direct : Oracle := ColourDomain.HallPeel.solveGraph

private theorem same_bit : direct (regionGraph cycle cycleCut true) = some true := by decide +kernel

private theorem diff_bit : direct (regionGraph cycle cycleCut false) = some true := by decide +kernel

private theorem exterior_bit : direct reducedCycle = some true := by decide +kernel

theorem cycle_visits : visit direct cycle = (some true,4) := by
  have a : visit direct (regionGraph cycle cycleCut true) = (some true,1) := by
    rw [visit.eq_def,cycle_same_terminal]
    exact congrArg (·,1) same_bit
  have b : visit direct (regionGraph cycle cycleCut false) = (some true,1) := by
    rw [visit.eq_def,cycle_diff_terminal]
    exact congrArg (·,1) diff_bit
  have c : visit direct reducedCycle = (some true,1) := by
    rw [visit.eq_def,cycle_after_terminal]
    exact congrArg (·,1) exterior_bit
  rw [visit.eq_def,cycle_selects]
  dsimp only
  rw [a,b]
  dsimp only
  rw [cycle_reduced]
  change ((visit direct reducedCycle).1,1+1+1+(visit direct reducedCycle).2) = _
  rw [c]
  rfl

theorem cycle_budget_is_tight : (visit direct cycle).2 = budget cycle.1.length := by
  rw [cycle_visits]
  rfl

theorem cycle_linear_budget_fails :
    weight cycle.1.length + 1 < (visit direct cycle).2 := by
  rw [cycle_visits]
  decide +kernel


theorem cycle_stack : execute direct cycle = reply (some true) [] := by
  rw [execute_agrees,cycle_visits]


def adjacentPorts : Graph := ([0,1,2,3],[(0,1),(0,2),(1,2),(0,3),(1,3)])

def adjacentCut : Region := ((0,1),[2])

theorem adjacent_selects : locate adjacentPorts = some adjacentCut := by decide +kernel

theorem adjacent_colourable : Colourable adjacentPorts 3 := by
  let paint (v : Nat) : Fin 3 := if v = 0 then 0 else if v = 1 then 1 else 2
  have proof : adjacentPorts.2.all (fun e => paint e.1 != paint e.2) = true := by decide +kernel
  refine ⟨paint,fun x _ y _ edge => ?_⟩
  rcases adjacent_iff.mp edge with a | b
  · exact bne_iff_ne.mp (List.all_eq_true.mp proof (x,y) a)
  · exact (bne_iff_ne.mp (List.all_eq_true.mp proof (y,x) b)).symm

private theorem adjacent_same_terminal : locate (regionGraph adjacentPorts adjacentCut true) = none := by decide +kernel

theorem adjacent_same_impossible : ¬ Colourable (regionGraph adjacentPorts adjacentCut true) 3 := by
  rintro ⟨f,fit⟩
  have member : 0 ∈ (regionGraph adjacentPorts adjacentCut true).1 := by decide +kernel
  have loop : adjacent (regionGraph adjacentPorts adjacentCut true) 0 0 = true := by decide +kernel
  exact fit 0 member 0 member loop rfl

noncomputable def positiveOnly : Oracle := fun g => by
  classical
  exact if Colourable g 3 then some true else none

theorem positive_only_sound : Sound positiveOnly := by
  classical
  intro g b hit
  by_cases can : Colourable g 3
  · have eq : true = b := by simpa only [positiveOnly,ite_eq_left can,Option.some.injEq] using hit
    subst b
    exact ⟨fun _ => can,fun _ => rfl⟩
  · simp [positiveOnly,can] at hit

theorem positive_only_accepts_colouring {g : Graph} (yes : Colourable g 3) : positiveOnly g = some true := by
  classical
  simp [positiveOnly,yes]

theorem positive_only_stalls : (visit positiveOnly adjacentPorts).1 = none := by
  have miss : positiveOnly (regionGraph adjacentPorts adjacentCut true) = none := by
    classical
    simp [positiveOnly,adjacent_same_impossible]
  have small : visit positiveOnly (regionGraph adjacentPorts adjacentCut true) = (none,1) := by
    rw [visit.eq_def,adjacent_same_terminal]
    exact congrArg (·,1) miss
  rw [visit.eq_def,adjacent_selects]
  dsimp only
  rw [small]

end CanonicalResidual.ColourApexFold.BalancedPort.Controls
