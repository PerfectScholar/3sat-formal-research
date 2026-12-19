import ResidualColourIntervalTileRun
import ResidualColourIntervalTileSearchNative
import ResidualColourOnePortPeelNative
import ResidualColourSequentialPeelNative

namespace CanonicalResidual.ColourApexFold.IntervalTile

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encName
private abbrev V := encNames
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encNetwork
private abbrev S := encOption H
private abbrev O := encOption encBool

private theorem within_size {base r : Graph} (inside : PairQuotient.Within base (some r)) :
    (H r).length ≤ (H (base.1,PairQuotient.pool base.1)).length := by
  obtain ⟨names,edges⟩ := inside r rfl
  have a := length_encList_sublist N names
  have b := length_encList_sublist E edges
  change (encNames r.1).length ≤ (encNames base.1).length at a
  change ((encList (encPair encName encName)) r.2).length ≤
    ((encList (encPair encName encName)) (PairQuotient.pool base.1)).length at b
  simp only [length_encPair]
  omega

theorem run_poly : ComputableInPolyTime run H H := by
  let counter : ComputableInPolyTime fuel H encUnary :=
    unary_add' ((length_list N).comp (fst V Es)) (const (encOut := encUnary) 1)
  let bound := (fst V Es).prod (PairQuotient.pool_poly.comp (fst V Es))
  let tick : ComputableInPolyTime (fun p : Graph × Graph => step p.2) (encPair H H) H := step_poly.comp (snd H H)
  exact (iterateWith_spec (step := fun _ st => step st) (id' (encIn := H)) counter PairQuotient.normalize_poly tick
    (fun g _ s => PairQuotient.Within g (some s)) PairQuotient.initial_within (fun _ _ _ _ h => step_within h)
    (size := fun g => (H (g.1,PairQuotient.pool g.1)).length) bound.polyBounded_length
    (fun _ _ _ _ h => within_size h)).1

def reduceCNF (cap : Nat) (f : CNF Nat) : Option Graph :=
  SequentialPeel.run cap (run (OnePortPeel.run (OrientationFeedback.compile f)))

theorem reduce_cnf_exact (cap : Nat) (f : CNF Nat) :
    PairQuotient.Feasible (reduceCNF cap f) ↔ f.Satisfiable :=
  (SequentialPeel.run_exact cap _).trans ((run_exact _).trans
    ((OnePortPeel.run_exact _).trans (OrientationFeedback.compile_exact f)))

attribute [local irreducible] SequentialPeel.run run OnePortPeel.run OrientationFeedback.compile in
theorem reduce_cnf_poly (cap : Nat) : ComputableInPolyTime (reduceCNF cap) encCNF S := by
  let first : ComputableInPolyTime (fun f => OnePortPeel.run (OrientationFeedback.compile f)) encCNF H :=
    OnePortPeel.run_poly.comp OrientationFeedback.compile_poly
  let middle : ComputableInPolyTime (fun f => run (OnePortPeel.run (OrientationFeedback.compile f))) encCNF H :=
    run_poly.comp first
  exact (SequentialPeel.run_poly cap).comp middle

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool := SequentialPeel.classify (reduceCNF cap f)

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (found : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := (SequentialPeel.classify_exact found).trans (reduce_cnf_exact cap f)

attribute [local irreducible] reduceCNF SequentialPeel.classify in
theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF O := by
  change ComputableInPolyTime (SequentialPeel.classify ∘ reduceCNF cap) encCNF O
  exact SequentialPeel.classify_poly.comp (reduce_cnf_poly cap)

private def traceSample : Graph := ([3,100,101],[(3,100),(100,101)])

theorem one_live_terminal_found : atStart traceSample 100 = some (none,some 3) := by decide +kernel

theorem exterior_leak_declined : atStart (121::traceSample.1,(101,121)::traceSample.2) 100 = none := by
  decide +kernel

theorem changed_internal_adjacency_declined : atStart (traceSample.1,(3,101)::traceSample.2) 100 = none := by
  decide +kernel

end CanonicalResidual.ColourApexFold.IntervalTile
