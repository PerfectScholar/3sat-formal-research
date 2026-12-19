import ResidualColourDominatedSearch
import ResidualColourDominatedPortsNative
import ResidualColourSequentialPeelNative

namespace CanonicalResidual.ColourApexFold.DominatedPorts

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoPortProjection.Discovery (Cut Region frame)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := TileKeys.encPorts
private abbrev Es := encList E
private abbrev H := encPair V Es
private abbrev C := encPair H E
private abbrev R := encPair E V
private abbrev S := encOption H
private abbrev O := encOption encBool

set_option maxHeartbeats 1000000

attribute [local irreducible] eligible TilePartialScan.parts TwoPortProjection.Discovery.frame in
private theorem atCut_poly : ComputableInPolyTime atCut C (encOption R) := by
  let rs := TilePartialScan.parts_poly.comp TileScan.frame_polytime
  let old := fst C V
  let interior := snd C V
  let query := old.fst'.prod (old.snd'.prod interior)
  let selected := findWithInput (test := fun (p : Cut) r => eligible (p.1,p.2,r)) rs (eligible_poly.comp query)
  exact optionMapWithInput (f := fun (p : Cut) r => (p.2,r)) selected (old.snd'.prod interior)

attribute [local irreducible] atCut TileScan.orderedCuts in
theorem locate_poly : ComputableInPolyTime locate H (encOption R) :=
  findSome_poly (offer := fun (g : Graph) e => atCut (g,e)) TileScan.orderedCuts_polytime atCut_poly

attribute [local irreducible] badNeighbourhood locate project in
theorem step_poly : ComputableInPolyTime step H S := by
  let keep := optionSome H
  let rewritten := optionGetDWithInput project_poly (keep.comp (fst H R))
  let attempt := optionElimWithInput (body := fun (g : Graph) r => (project (g,r)).getD (some g))
    locate_poly keep rewritten
  exact (bad_neighbourhood_poly.ite (const (encOut := S) none) attempt).of_enc_eq
    (fun g => by cases h : locate g <;> simp [step,h])

attribute [local irreducible] step in
private theorem advance_poly : ComputableInPolyTime advance S S :=
  (optionElimWithInput (body := fun (_ : Option Graph) g => step g)
    (id' (encIn := S)) (const (encOut := S) none) (step_poly.comp (snd S H))).of_enc_eq
    (fun s => by cases s <;> rfl)

private theorem within_bits {original : Graph} {s : Option Graph} (bound : PairQuotient.Within original s) :
    (S s).length ≤ (S (some (original.1,PairQuotient.pool original.1))).length := by
  cases s with
  | none => simp [encOption_none,encOption_some]
  | some g =>
    obtain ⟨names,edges⟩ := bound g rfl
    have a := length_encList_sublist N names
    have b := length_encList_sublist E edges
    change (V g.1).length ≤ (V original.1).length at a
    change (Es g.2).length ≤ (Es (PairQuotient.pool original.1)).length at b
    simp only [encOption_some,List.length_cons,length_encPair]
    omega

theorem run_poly : ComputableInPolyTime run H S := by
  let initial := (optionSome H).comp PairQuotient.normalize_poly
  let bound := (optionSome H).comp ((fst V Es).prod (PairQuotient.pool_poly.comp (fst V Es)))
  let count := unary_add' ((length_list N).comp (fst V Es)) (const (encOut := encUnary) 1)
  let tick := advance_poly.comp (snd H S)
  exact (iterateWith_spec (step := fun _ s => advance s) (id' (encIn := H)) count initial tick
    (fun g _ s => PairQuotient.Within g s) PairQuotient.initial_within (fun _ _ _ _ h => advance_within h)
    (size := fun g => (S (some (g.1,PairQuotient.pool g.1))).length) bound.polyBounded_length
    (fun _ _ _ _ h => within_bits h)).1

def reduceCNF (cap : Nat) (f : CNF Nat) : Option Graph :=
  (run (OrientationFeedback.compile f)).bind (SequentialPeel.run cap)

theorem reduce_cnf_exact (cap : Nat) (f : CNF Nat) :
    PairQuotient.Feasible (reduceCNF cap f) ↔ f.Satisfiable := by
  have before := (run_exact (OrientationFeedback.compile f)).trans (OrientationFeedback.compile_exact f)
  cases h : run (OrientationFeedback.compile f) with
  | none => simpa only [reduceCNF,h,Option.bind_none] using before
  | some g =>
    rw [h] at before
    simpa only [reduceCNF,h,Option.bind_some] using (SequentialPeel.run_exact cap g).trans before

attribute [local irreducible] run SequentialPeel.run OrientationFeedback.compile in
theorem reduce_cnf_poly (cap : Nat) : ComputableInPolyTime (reduceCNF cap) encCNF S :=
  (optionElimWithInput (body := fun (_ : CNF Nat) h => SequentialPeel.run cap h)
    (run_poly.comp OrientationFeedback.compile_poly) (const (encOut := S) none)
    ((SequentialPeel.run_poly cap).comp (snd encCNF H))).of_enc_eq
    (fun f => by cases h : run (OrientationFeedback.compile f) <;> simp [reduceCNF,h])

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool := SequentialPeel.classify (reduceCNF cap f)

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (found : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := (SequentialPeel.classify_exact found).trans (reduce_cnf_exact cap f)

attribute [local irreducible] reduceCNF SequentialPeel.classify in
theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF O :=
  SequentialPeel.classify_poly.comp (reduce_cnf_poly cap)

end CanonicalResidual.ColourApexFold.DominatedPorts
