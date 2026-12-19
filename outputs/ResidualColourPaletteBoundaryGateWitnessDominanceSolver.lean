import ResidualColourPaletteBoundaryGateWitnessDominance

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance

open Cslib.Logic.PL
open Support (Scope Setup)

set_option maxRecDepth 6400
set_option maxHeartbeats 1100000

def tryDominance (p : Latent.Frame) : Option Bool :=
  Exchange.binaryAnswer (p.1.1,project (p.2,p.1.2.map demand))

def solve (s : Scope) : Option Bool :=
  let p := Exchange.attach (Latent.openFrame s)
  (tryDominance p).orElse (fun _ => Exchange.finish p)

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else solve (Roots.preparedScope q)

def run (f : CNF Nat) : Option Bool :=
  (attempt (WitnessSplit.prepare f)).orElse (fun _ => Generated.run f)

theorem binaryAnswer_available (b rows : CNF Nat) :
    (Exchange.binaryAnswer (b,rows)).isSome = true ↔ ∀ r ∈ rows,r.length ≤ 2 := by
  constructor
  · intro found
    have flag : (rows.all fun r => Decidable.decide (r.length ≤ 2)) = true := by
      by_contra missing
      have off := Bool.eq_false_iff.mpr missing
      simp only [Exchange.binaryAnswer,off,Bool.false_eq_true,ite_false,Option.isSome_none] at found
    exact fun r hr => of_decide_eq_true (List.all_eq_true.mp flag r hr)
  · intro short
    have flag := List.all_eq_true.mpr (fun r hr => decide_eq_true (short r hr))
    simp [Exchange.binaryAnswer,flag]

theorem previous_availability (p : Latent.Frame) (found : (Exchange.tryQuotient p).isSome = true) :
    (tryDominance p).isSome = true := by
  apply (binaryAnswer_available _ _).mpr
  exact binary_when_equality_binary _ ((binaryAnswer_available _ _).mp found)

theorem tryDominance_exact {s : Scope} {ans : Bool}
    (found : tryDominance (Exchange.attach (Latent.openFrame s)) = some ans) :
    ans = true ↔ (Semantic.fold s).Satisfiable :=
  (Exchange.binaryAnswer_exact (compiled_binary _) found).trans
    ((project_exact (compiled_binary _)).trans
      ((all_demands_exact s).trans (Semantic.fold_exact s).symm))

theorem solve_exact {s : Scope} {b : Bool} (hit : solve s = some b) :
    b = true ↔ (Semantic.fold s).Satisfiable :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_sound
    (fun _ seen => tryDominance_exact seen) (fun _ seen => Exchange.finish_exact seen) hit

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

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance