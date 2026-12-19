import ResidualColourPortPhaseForceRun

namespace CanonicalResidual.ColourApexFold.PortPhaseForce

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open PairQuotient (Within pool)
open TwoPortProjection (interior)
open TwoPortProjection.Discovery (frame)
open TilePartialScan (parts)

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev Vs := encList V
private abbrev E := TileKeys.encPorts
private abbrev H := TileKeys.encNetwork
private abbrev C := encPair H E
private abbrev T := encPair C B
private abbrev P := encPair C V
private abbrev F := encPair C Vs
private abbrev D := encOption B
private abbrev L := encPair E B
private abbrev O := encOption L
private abbrev Q := encPair H L

set_option maxHeartbeats 1200000

theorem materialize_poly : ComputableInPolyTime materialize T H := by
  let inp := fst C B
  exact (snd C B).ite (PairQuotient.identify_poly.comp inp) (PairQuotient.add_edge_poly.comp inp)

theorem rejects_poly : ComputableInPolyTime rejects T B :=
  beq (EdgeCutFactor.solve_graph_poly.comp materialize_poly) (const (encOut := D) (some false))

theorem excluded_poly : ComputableInPolyTime excluded C D := by
  let cut := id' (encIn := C)
  let same := rejects_poly.comp (cut.prod (const (encOut := B) true))
  let other := rejects_poly.comp (cut.prod (const (encOut := B) false))
  exact same.ite (const (encOut := D) (some true))
    (other.ite (const (encOut := D) (some false)) (const (encOut := D) none))

private theorem interior_poly : ComputableInPolyTime (fun p : Component => interior p.1.1 p.1.2 p.2) P H := by
  let q := fst C V
  let e := q.snd'
  let list := cons' e.fst' (cons' e.snd' (snd C V))
  exact induce_poly.comp (q.fst'.prod list)

theorem in_component_poly : ComputableInPolyTime inComponent P D :=
  excluded_poly.comp (interior_poly.prod (fst C V).snd')

attribute [local irreducible] inComponent parts TwoPortProjection.Discovery.frame in
theorem at_pair_poly : ComputableInPolyTime atPair C D := by
  let offer := in_component_poly.comp ((fst F V).fst'.prod (snd F V))
  let checked := findSome_poly (offer := fun (p : Cut × List (List Nat)) r => inComponent (p.1,r))
    (snd C Vs) offer
  exact checked.comp ((id' (encIn := C)).prod (TilePartialScan.parts_poly.comp TileScan.frame_polytime))

private theorem map_learning_poly :
    ComputableInPolyTime (fun p : Cut => (atPair p).map (p.2,·)) C O := by
  let ans := snd C B
  exact optionMapWithInput (f := fun (p : Cut) same => (p.2,same)) at_pair_poly
    ((fst C B).snd'.prod ans)

theorem scan_poly : ComputableInPolyTime scan H O :=
  findSome_poly (offer := fun g e => (atPair (g,e)).map (e,·))
    PairQuotient.candidates_poly map_learning_poly

theorem enforce_poly : ComputableInPolyTime enforce Q H := by
  let p := id' (encIn := Q)
  let q := p.fst'.prod p.snd'.fst'
  exact PairQuotient.normalize_poly.comp (materialize_poly.comp (q.prod (bool_not.comp p.snd'.snd')))

theorem step_poly : ComputableInPolyTime step H H := by
  exact (optionElimWithInput (body := fun g learned => enforce (g,learned))
    scan_poly id' enforce_poly).of_enc_eq (fun g => by cases h : scan g <;> simp [step,h])

private theorem graph_bits {g st : Graph} (within : Within g (some st)) :
    (H st).length ≤ (H (g.1,pool g.1)).length := by
  obtain ⟨names,edges⟩ := within st rfl
  have a : (V st.1).length ≤ (V g.1).length := length_encList_sublist N names
  have b := length_encList_sublist E edges
  change (encPair V (encList E) st).length ≤ (encPair V (encList E) (g.1,pool g.1)).length
  simp only [length_encPair]
  omega

theorem run_poly : ComputableInPolyTime run H H := by
  let cap := (fst V (encList E)).prod (PairQuotient.pool_poly.comp (fst V (encList E)))
  let tick := step_poly.comp (snd H H)
  exact (iterateWith_spec (step := fun _ st => step st) (id' (encIn := H)) PairQuotient.fuel_poly
    PairQuotient.normalize_poly tick (fun g _ st => Within g (some st))
    PairQuotient.initial_within (fun _ _ _ _ h => step_within h)
    (size := fun g => (H (g.1,pool g.1)).length) cap.polyBounded_length (fun _ _ _ _ h => graph_bits h)).1

def solveGraph (g : Graph) : Option Bool := EdgeCutFactor.solveGraph (run g)

theorem solve_graph_exact {g : Graph} {b : Bool} (answer : solveGraph g = some b) : b = true ↔ Colourable g 3 :=
  (EdgeCutFactor.solve_graph_exact answer).trans (run_exact g)

theorem solve_graph_poly : ComputableInPolyTime solveGraph H D := EdgeCutFactor.solve_graph_poly.comp run_poly

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (solveGraph (OrientationFeedback.compile f)).orElse fun _ => EdgeCutFactor.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF cap f = some b) : b = true ↔ f.Satisfiable := by
  cases test : solveGraph (OrientationFeedback.compile f) with
  | none => exact EdgeCutFactor.solve_cnf_exact (by simpa [solveCNF,test] using hit)
  | some found =>
    have eq : found = b := by simpa [solveCNF,test] using hit
    subst found
    exact (solve_graph_exact test).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : EdgeCutFactor.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases test : solveGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,test] using previous
  | some found =>
    have proper := (solve_graph_exact test).trans (OrientationFeedback.compile_exact f)
    have agrees : found = b := Bool.eq_iff_iff.mpr (proper.trans (EdgeCutFactor.solve_cnf_exact previous).symm)
    simp [solveCNF,test,agrees]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF D := by
  let primary := solve_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) value => some value)
    primary (EdgeCutFactor.solve_cnf_poly cap) ((optionSome B).comp (snd encCNF B))).of_enc_eq
    (fun f => by cases h : solveGraph (OrientationFeedback.compile f) <;> simp [solveCNF,h])

end CanonicalResidual.ColourApexFold.PortPhaseForce
