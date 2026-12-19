import ResidualColourNeighbourhoodTwoPort
import ResidualColourUndecidedFixedPoint

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodTwoPort

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open ColourApexFold
open ColourApexFold.SquareParityPadding (Scoped)
open ColourApexFold.TwoPortProjection
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.ColourCyclicCover (RawUndecided)

set_option maxRecDepth 18500
set_option maxHeartbeats 1350000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev L := encList E
private abbrev H := encPair V L
private abbrev B := encBool
private abbrev C := encCNF
private abbrev Q := encPair H (encPair E V)
private abbrev J := encPair H E
private abbrev T := encPair B B
private abbrev S := encOption H
private abbrev O := encOption B

private theorem local_graph_poly : ComputableInPolyTime localGraph Q J :=
  interior_poly.prod (snd H (encPair E V)).fst'

private theorem impose_poly :
    ComputableInPolyTime (fun p : Local × Bool => impose p.1 p.2) (encPair J B) H := by
  let input := fst J B
  exact PairQuotient.normalize_poly.comp ((snd J B).ite (PairQuotient.identify_poly.comp input)
    (PairQuotient.add_edge_poly.comp input))

private theorem solve_phase_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Local × Bool => solvePhase cap p.1 p.2) (encPair J B) O :=
  (bool_and' (snd J B) (adjacent_poly.comp (fst J B))).ite (const (some false))
    ((NeighbourhoodThird.solve_graph_poly cap).comp impose_poly)

theorem phase_table_poly (cap : Nat) : ComputableInPolyTime (phaseTable cap) J (encOption T) := by
  let yes := (solve_phase_poly cap).comp ((id' (encIn := J)).prod (const (encOut := B) true))
  let no := (solve_phase_poly cap).comp ((id' (encIn := J)).prod (const (encOut := B) false))
  have both := optionMapWithInput (f := fun (p : Local × Bool) different => (p.2,different))
    (no.comp (fst J B)) ((fst (encPair J B) B).snd'.prod (snd (encPair J B) B))
  exact (optionElimWithInput
    (body := fun (p : Local) equal => (solvePhase cap p false).map fun different => (equal,different))
    yes (const (encOut := encOption T) none) both).of_enc_eq (fun p => by
      simp only [phaseTable,Function.comp_apply]
      cases solvePhase cap p true <;> rfl)

theorem project_poly (cap : Nat) : ComputableInPolyTime (project cap) Q (encOption S) :=
  optionMapWithInput (f := fun (p : Proposal) (t : Bool × Bool) =>
    TwoPortProjection.rewrite p.1 p.2.1 p.2.2 t.1 t.2) ((phase_table_poly cap).comp local_graph_poly) rewrite_polytime

private theorem at_cut_poly (cap : Nat) : ComputableInPolyTime (atCut cap) J (encOption S) :=
  findSome_poly (offer := fun (q : Discovery.Cut) r => project cap (q.1,q.2,r))
    (NeighbourhoodComponent.regions_poly.comp Discovery.frame_poly)
    ((project_poly cap).comp ((fst J V).fst'.prod ((fst J V).snd'.prod (snd J V))))

theorem locate_poly (cap : Nat) : ComputableInPolyTime (locate cap) H (encOption S) :=
  findSome_poly (offer := fun (g : Graph) e => atCut cap (g,e)) Discovery.pairs_poly (at_cut_poly cap)

private theorem advance_poly (cap : Nat) : ComputableInPolyTime (advance cap) S S := by
  let onGraph := optionGetDWithInput (locate_poly cap) (optionSome H)
  exact (optionElimWithInput (body := fun (_ : Option Graph) g => (locate cap g).getD (some g))
    (id' (encIn := S)) (const (encOut := S) none) (onGraph.comp (snd S H))).of_enc_eq
      (fun s => by cases s <;> rfl)

private theorem within_size {g : Graph} {s : Option Graph} (within : PairQuotient.Within g s) :
    (S s).length ≤ (S (some (g.1,PairQuotient.pool g.1))).length := by
  cases s with
  | none => simp [encOption_none,encOption_some]
  | some h =>
    obtain ⟨names,edges⟩ := within h rfl
    have ns := length_encList_sublist N names
    have es := length_encList_sublist E edges
    change (V h.1).length ≤ (V g.1).length at ns
    change (L h.2).length ≤ (L (PairQuotient.pool g.1)).length at es
    simp only [encOption_some,List.length_cons,length_encPair]
    omega

theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) H S := by
  let init := (optionSome H).comp PairQuotient.normalize_poly
  let bound := (optionSome H).comp ((fst V L).prod (PairQuotient.pool_poly.comp (fst V L)))
  let counter : ComputableInPolyTime fuel H U :=
    unary_add' ((length_list N).comp (fst V L)) (const (encOut := U) 1)
  let tick := (advance_poly cap).comp (snd H S)
  exact (iterateWith_spec (step := fun (_ : Graph) s => advance cap s) (id' (encIn := H)) counter init tick
    (fun g _ s => PairQuotient.Within g s) PairQuotient.initial_within (fun _ _ _ _ h => advance_within h)
    (size := fun g => (S (some (g.1,PairQuotient.pool g.1))).length) bound.polyBounded_length
    (fun _ _ _ _ h => within_size h)).1

def finish (cap : Nat) (s : Option Graph) : Option Bool :=
  s.elim (some false) (NeighbourhoodComponent.solveGraph cap)

def solveGraph (cap : Nat) (g : Graph) : Option Bool :=
  (NeighbourhoodComponent.solveGraph cap g).orElse (fun _ => finish cap (run cap g))

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (readColourGraph (paritySource f)).bind (solveGraph cap)

theorem keeps_prior_graph (cap : Nat) {g : Graph} {b : Bool}
    (prior : NeighbourhoodComponent.solveGraph cap g = some b) : solveGraph cap g = some b := by
  simp only [solveGraph,prior,Option.orElse_some]

theorem solve_graph_exact (cap : Nat) {g : Graph} (scope : Scoped g) {b : Bool}
    (hit : solveGraph cap g = some b) : b = true ↔ Colourable g 3 := by
  cases prior : NeighbourhoodComponent.solveGraph cap g with
  | some a =>
    have eq : a = b := Option.some.inj ((keeps_prior_graph cap prior).symm.trans hit)
    subst b
    exact NeighbourhoodComponent.solve_graph_exact cap scope prior
  | none =>
    have reduced : finish cap (run cap g) = some b := by simpa only [solveGraph,prior,Option.orElse_none] using hit
    have exactRun := run_exact cap g
    cases state : run cap g with
    | none =>
      rw [state] at reduced
      have eq : b = false := (Option.some.inj reduced).symm
      subst b
      rw [state] at exactRun
      simpa only [PairQuotient.Feasible,Option.elim_none,Bool.false_eq_true] using exactRun
    | some h =>
      rw [state] at exactRun reduced
      exact (NeighbourhoodComponent.solve_graph_exact cap (run_scoped state) reduced).trans exactRun

theorem solve_cnf_exact (cap : Nat) {f : CNF Nat} {b : Bool} (hit : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,read,answer⟩ := Option.bind_eq_some_iff.mp hit
  exact (solve_graph_exact cap (read_colour_checked read).2.1 answer).trans
    ((read_colour_exact read).symm.trans (parity_source_sat f))

theorem keeps_prior_cnf (cap : Nat) {f : CNF Nat} {b : Bool}
    (prior : NeighbourhoodComponent.solveCNF cap f = some b) : solveCNF cap f = some b := by
  obtain ⟨g,read,answer⟩ := Option.bind_eq_some_iff.mp prior
  simp only [solveCNF,read,Option.bind_some,keeps_prior_graph cap answer]

private theorem finish_poly (cap : Nat) : ComputableInPolyTime (finish cap) S O :=
  (optionElimWithInput (body := fun (_ : Option Graph) g => NeighbourhoodComponent.solveGraph cap g)
    (id' (encIn := S)) (const (encOut := O) (some false))
    ((NeighbourhoodComponent.solve_graph_poly cap).comp (snd S H))).of_enc_eq
    (fun s => by cases s <;> rfl)

theorem solve_graph_poly (cap : Nat) : ComputableInPolyTime (solveGraph cap) H O :=
  (optionElimWithInput (body := fun (_ : Graph) b => some b) (NeighbourhoodComponent.solve_graph_poly cap)
    ((finish_poly cap).comp (run_poly cap)) ((optionSome B).comp (snd H B))).of_enc_eq
    (fun g => by unfold solveGraph; cases NeighbourhoodComponent.solveGraph cap g <;> rfl)

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => solveGraph cap g)
    (read_colour_graph_poly.comp parity_source_poly) (const (encOut := O) none)
    ((solve_graph_poly cap).comp (snd C H))).of_enc_eq
    (fun f => by unfold solveCNF; simp only [Function.comp_apply]; cases readColourGraph (paritySource f) <;> rfl)

private def complete (cap : Nat) (fallback : CNF Nat → Bool) (f : CNF Nat) : Bool :=
  (solveCNF cap f).elim (fallback f) id

theorem P_eq_NP_if_decides_remaining (cap : Nat) (fallback : CNF Nat → Bool)
    (time : ComputableInPolyTime fallback C B)
    (exact : ∀ g, RawUndecided cap g → solveCNF cap (rawColourQuery g) = none →
      (fallback (rawColourQuery g) = true ↔ (rawColourQuery g).Satisfiable))
    {I : Type} (enc : I ↪ List Bool) : P enc = NP enc := by
  apply NeighbourhoodComponent.P_eq_NP_if_decides_raw_fixed_points cap (complete cap fallback) _ _ enc
  · exact optionElimWithInput (body := fun (_ : CNF Nat) b => b) (solve_cnf_poly cap) time (snd C B)
  · intro g fixed
    cases result : solveCNF cap (rawColourQuery g) with
    | none => simpa only [complete,result,Option.elim_none] using exact g fixed result
    | some b => simpa only [complete,result,Option.elim_some,id_eq] using solve_cnf_exact cap result

#print axioms phase_table_poly
#print axioms locate_poly
#print axioms run_poly
#print axioms solve_cnf_exact
#print axioms solve_cnf_poly
#print axioms keeps_prior_cnf
#print axioms P_eq_NP_if_decides_remaining

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodTwoPort
