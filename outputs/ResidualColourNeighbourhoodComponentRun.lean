import ResidualColourNeighbourhoodComponent

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodComponent

open Cslib.Logic.PL
open ColourApexFold (Colourable adjacent_iff)
open ColourApexFold.SquareParityPadding (Scoped)
open ColourApexFold.OnePortPeel (induced_scope)

set_option maxRecDepth 17500
set_option maxHeartbeats 900000

def tryPort (g : ColourGraph) (port : Option Nat) : Option ColourGraph :=
  let h := trim g port
  if h.1.length < g.1.length then some h else none

def locate (g : ColourGraph) : Option ColourGraph := (ports g).findSome? (tryPort g)

theorem locate_exact {g h : ColourGraph} (step : locate g = some h) :
    ∃ p ∈ ports g, h = trim g p ∧ h.1.length < g.1.length := by
  obtain ⟨port,listed,result⟩ := List.exists_of_findSome?_eq_some step
  by_cases shrinks : (trim g port).1.length < g.1.length
  · have found : some (trim g port) = some h := by simpa [tryPort,shrinks] using result
    exact ⟨port,listed,(Option.some.inj found).symm,by simpa [(Option.some.inj found).symm] using shrinks⟩
  · simp [tryPort,shrinks] at result

abbrev State := Bool × ColourGraph

def tick (s : State) : State :=
  if s.1 then s else (locate s.2).elim (true,s.2) (fun h => (false,h))

def rounds (g : ColourGraph) (n : Nat) : State := tick^[n] (false,g)

def fuel (g : ColourGraph) : Nat := g.1.length+1

def run (g : ColourGraph) : ColourGraph := (rounds g (fuel g)).2

structure ValidRound (g : ColourGraph) (n : Nat) (s : State) : Prop where
  names : s.2.1.Sublist g.1
  edges : s.2.2.Sublist g.2
  scope : Scoped g → Scoped s.2
  equiv : Colourable s.2 3 ↔ Colourable g 3
  frozen : s.1 = true → locate s.2 = none
  budget : s.1 = false → s.2.1.length+n ≤ g.1.length

theorem rounds_valid (g : ColourGraph) (n : Nat) : ValidRound g n (rounds g n) := by
  induction n with
  | zero =>
    exact ⟨List.Sublist.refl _,List.Sublist.refl _,id,Iff.rfl,
      fun never => (Bool.false_ne_true never).elim,fun _ => Nat.le_refl _⟩
  | succ n ih =>
    rw [rounds,Function.iterate_succ_apply']
    change ValidRound g (n+1) (tick (rounds g n))
    generalize same : rounds g n = s at ih ⊢
    obtain ⟨flag,h⟩ := s
    cases flag with
    | true =>
      have stopped : tick (true,h) = (true,h) := rfl
      rw [stopped]
      exact ⟨ih.names,ih.edges,ih.scope,ih.equiv,ih.frozen,fun never => (Bool.false_ne_true never.symm).elim⟩
    | false =>
      cases checked : locate h with
      | none =>
        have stops : tick (false,h) = (true,h) := by simp [tick,checked]
        rw [stops]
        exact ⟨ih.names,ih.edges,ih.scope,ih.equiv,fun _ => checked,fun never => (Bool.false_ne_true never.symm).elim⟩
      | some one =>
        have advance : tick (false,h) = (false,one) := by simp [tick,checked]
        rw [advance]
        obtain ⟨port,listed,rfl,strict⟩ := locate_exact checked
        have less := trim_is_induced h port
        refine ⟨less.1.trans ih.names,less.2.trans ih.edges,fun _ => induced_scope _ _,
          (trim_exact listed).trans ih.equiv,fun never => (Bool.false_ne_true never).elim,?_⟩
        intro _
        have bound := ih.budget rfl
        change h.1.length+n ≤ g.1.length at bound
        change (trim h port).1.length+(n+1) ≤ g.1.length
        omega

theorem run_fixed (g : ColourGraph) : locate (run g) = none := by
  have spec := rounds_valid g (fuel g)
  apply spec.frozen
  cases flag : (rounds g (fuel g)).1 with
  | true => rfl
  | false =>
    have impossible := spec.budget flag
    have fuelEnough : g.1.length < fuel g := Nat.lt_succ_self _
    omega

theorem run_exact (g : ColourGraph) : Colourable (run g) 3 ↔ Colourable g 3 :=
  (rounds_valid g (fuel g)).equiv

theorem run_scoped {g : ColourGraph} (scope : Scoped g) : Scoped (run g) :=
  (rounds_valid g (fuel g)).scope scope

private theorem colour_empty_edges {g : ColourGraph} (noneLeft : g.2 = []) : Colourable g 3 := by
  refine ⟨fun _ => 0,?_⟩
  intro u _ v _ edge
  simp [adjacent_iff,noneLeft] at edge

def solveReduced (cap : Nat) (h : ColourGraph) : Option Bool :=
  if h.2.isEmpty then some true else NeighbourhoodThird.solveGraph cap h

def fromReduction (cap : Nat) (g h : ColourGraph) : Option Bool :=
  if h.1.length < g.1.length then
    (solveReduced cap h).orElse (fun _ => Saturation.solveGraph cap g)
  else Saturation.solveGraph cap g

def solveGraph (cap : Nat) (g : ColourGraph) : Option Bool :=
  if NeighbourhoodThird.guard g then some true else fromReduction cap g (run g)

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (readColourGraph (paritySource f)).bind (solveGraph cap)

theorem solve_reduced_exact (cap : Nat) {h : ColourGraph} (scope : Scoped h) {b : Bool}
    (found : solveReduced cap h = some b) : b = true ↔ Colourable h 3 := by
  by_cases empty : h.2.isEmpty = true
  · have value : true = b := Option.some.inj (by simpa [solveReduced,empty] using found)
    simp [← value,colour_empty_edges (List.isEmpty_iff.mp empty)]
  · exact NeighbourhoodThird.solve_graph_exact cap scope (by simpa [solveReduced,empty] using found)

theorem solve_graph_exact (cap : Nat) {g : ColourGraph} (scope : Scoped g) {b : Bool}
    (found : solveGraph cap g = some b) : b = true ↔ Colourable g 3 := by
  by_cases direct : NeighbourhoodThird.guard g = true
  · have value : true = b := Option.some.inj (by simpa [solveGraph,direct] using found)
    simp [← value,NeighbourhoodThird.guard_sound scope direct]
  by_cases shrinks : (run g).1.length < g.1.length
  · cases reduced : solveReduced cap (run g) with
    | none => exact Saturation.solve_graph_exact cap scope (by simpa [solveGraph,direct,fromReduction,shrinks,reduced] using found)
    | some c =>
      have eq : some c = some b := by simpa [solveGraph,direct,fromReduction,shrinks,reduced] using found
      obtain rfl := Option.some.inj eq
      exact (solve_reduced_exact cap (run_scoped scope) reduced).trans (run_exact g)
  · exact Saturation.solve_graph_exact cap scope (by simpa [solveGraph,direct,fromReduction,shrinks] using found)

theorem solve_cnf_exact (cap : Nat) {f : CNF Nat} {b : Bool}
    (found : solveCNF cap f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨g,read,output⟩ := Option.bind_eq_some_iff.mp found
  exact (solve_graph_exact cap (read_colour_checked read).2.1 output).trans
    ((read_colour_exact read).symm.trans (parity_source_sat f))

theorem keeps_prior_graph (cap : Nat) {g : ColourGraph} (scope : Scoped g) {b : Bool}
    (old : NeighbourhoodThird.solveGraph cap g = some b) : solveGraph cap g = some b := by
  cases newer : solveGraph cap g with
  | some c =>
    have same : c = b := Bool.eq_iff_iff.mpr
      ((solve_graph_exact cap scope newer).trans (NeighbourhoodThird.solve_graph_exact cap scope old).symm)
    rw [same]
  | none =>
    have miss : ¬ NeighbourhoodThird.guard g = true := by
      intro yes
      simp [solveGraph,yes] at newer
    have prior : Saturation.solveGraph cap g = some b := by
      simpa [NeighbourhoodThird.solveGraph,miss] using old
    by_cases shrinks : (run g).1.length < g.1.length
    · cases reduced : solveReduced cap (run g) <;> simp [solveGraph,miss,fromReduction,shrinks,reduced,prior] at newer
    · simp [solveGraph,miss,fromReduction,shrinks,prior] at newer

theorem keeps_prior_cnf (cap : Nat) {f : CNF Nat} {b : Bool}
    (old : NeighbourhoodThird.solveCNF cap f = some b) : solveCNF cap f = some b := by
  obtain ⟨g,read,output⟩ := Option.bind_eq_some_iff.mp old
  simp [solveCNF,read,keeps_prior_graph cap (read_colour_checked read).2.1 output]

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodComponent
