import ResidualColourPaletteBoundaryGateWitnessMinimalPinsLogic

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open Support (Scope Setup)

set_option maxRecDepth 6400
set_option maxHeartbeats 1100000

abbrev Cached := Latent.Frame × CNF Nat

def cache (p : CNF Nat × Indexed) : Cached :=
  let o := build p.1
  ((p,o),closedCatalog (o,p.2.map demand))

def checkRows (p : Cached) : Option Bool := check (p.1.2,p.2)

def finishRows (p : Cached) : Option Bool :=
  let base := p.1.1.1
  let o := p.1.2
  let keep := Latent.reduce (o,p.2.zipIdx,Latent.active (o,p.1.1.2))
  Semantic.solveWith (base,o,keep.map Prod.fst)

def probe (s : Scope) : Option Bool := checkRows (cache (Latent.openFrame s))

def solve (s : Scope) : Option Bool :=
  let p := cache (Latent.openFrame s)
  (checkRows p).orElse (fun _ => finishRows p)

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else solve (Roots.preparedScope q)

def run (f : CNF Nat) : Option Bool :=
  (attempt (WitnessSplit.prepare f)).orElse (fun _ => Generated.run f)

theorem all_demands_exact (s : Scope) :
    (binary s ++ s.2.zipIdx.map demand).Satisfiable ↔ WitnessSplit.Covered s.1 s.2 := by
  apply compiled_demands_exact (s := s) (fun _ hr => hr)
  intro u hu
  exact ⟨u,hu,(entails_exact (compiled_binary _) (compiled_zero _) _ _).mp
    (entails_refl (compiled_binary _) (compiled_zero _) u)⟩

theorem probe_exact {s : Scope} {b : Bool} (hit : probe s = some b) :
    b = true ↔ (Semantic.fold s).Satisfiable := by
  have live : (binary s).Satisfiable := ⟨fun _ => false,compiled_zero _⟩
  exact (evaluate_exact (compiled_binary _) live hit).trans
    ((all_demands_exact s).trans (Semantic.fold_exact s).symm)

theorem solve_exact {s : Scope} {b : Bool} (hit : solve s = some b) :
    b = true ↔ (Semantic.fold s).Satisfiable :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_sound
    (fun _ seen => probe_exact seen) (fun _ seen => Saturation.solve_exact seen) hit

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt (WitnessSplit.prepare f) = some b) :
    b = true ↔ f.Satisfiable := by
  apply Iff.trans _ (Semantic.foldCNF_exact f)
  by_cases closed : (WitnessSplit.prepare f).1 = true
  · have result : false = b := by simpa [attempt,closed] using hit
    have folded : Semantic.foldCNF f = [[]] := by simp [Semantic.foldCNF,Semantic.foldPrepared,closed]
    rw [← result,folded]
    exact iff_of_false (by decide) (by rintro ⟨a,ha⟩; simp [CNF.eval_cons] at ha)
  · have result : solve (Roots.preparedScope (WitnessSplit.prepare f)) = some b := by simpa [attempt,closed] using hit
    simpa [Semantic.foldCNF,Semantic.foldPrepared,closed] using solve_exact result

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_sound
    (fun _ seen => attempt_exact seen) (fun _ seen => Generated.run_exact seen) hit

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins