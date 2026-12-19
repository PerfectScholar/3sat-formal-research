import ResidualColourPaletteBoundaryGateWitnessExchangeQuotient

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build conflict_exact)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Binary)
open Support (Scope Setup)

set_option maxRecDepth 6400
set_option maxHeartbeats 1350000

def attach (p : CNF Nat × Indexed) : Latent.Frame := (p,build p.1)

def binaryAnswer (p : CNF Nat × CNF Nat) : Option Bool :=
  if p.2.all (fun r => Decidable.decide (r.length ≤ 2)) then some (!(build (p.1 ++ p.2)).1) else none

def tryQuotient (p : Latent.Frame) : Option Bool :=
  binaryAnswer (p.1.1,Quotient.project (p.2,p.1.2.map demand))

def resolve (p : MinimalPins.Cached) : Option Bool :=
  (checkWithRepair (p.1.2,p.2)).orElse (fun _ => MinimalPins.finishRows p)

def finish (p : Latent.Frame) : Option Bool :=
  resolve (p,closedCatalog (p.2,p.1.2.map demand))

def solve (s : Scope) : Option Bool :=
  let p := attach (Latent.openFrame s)
  (tryQuotient p).orElse (fun _ => finish p)

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else solve (Roots.preparedScope q)

def run (f : CNF Nat) : Option Bool :=
  (attempt (WitnessSplit.prepare f)).orElse (fun _ => Generated.run f)

theorem binaryAnswer_exact {b rows : CNF Nat} (thin : Binary b) {ans : Bool}
    (found : binaryAnswer (b,rows) = some ans) : ans = true ↔ (b ++ rows).Satisfiable := by
  unfold binaryAnswer at found
  split at found
  · rename_i small
    have shortAll : Binary (b ++ rows) := by
      intro r hr
      rcases List.mem_append.mp hr with orig | after
      · exact thin r orig
      · exact of_decide_eq_true (List.all_eq_true.mp small r after)
    obtain rfl := Option.some.inj found
    classical
    have unsat : (build (b ++ rows)).1 = true ↔ ¬ (b ++ rows).Satisfiable := conflict_exact shortAll
    change (!(build (b ++ rows)).1) = true ↔ (b ++ rows).Satisfiable
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact (not_congr unsat).trans not_not
  · contradiction

private theorem fullCatalog_exact {b rows : CNF Nat} (thin : Binary b) :
    (b ++ closedCatalog (build b,rows)).Satisfiable ↔ (b ++ rows).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨base,extended⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans model)
    have orig : rows.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp extended r (List.mem_append_left _ hr)
    exact ⟨a,by simp [CNF.eval_append,base,orig]⟩
  · rintro ⟨a,model⟩
    obtain ⟨base,orig⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans model)
    have derived := close_entailed thin base orig
    exact ⟨a,by simp [closedCatalog,CNF.eval_append,base,orig,derived]⟩

theorem tryQuotient_exact {s : Scope} {ans : Bool}
    (found : tryQuotient (attach (Latent.openFrame s)) = some ans) :
    ans = true ↔ (Semantic.fold s).Satisfiable :=
  (binaryAnswer_exact (compiled_binary _) found).trans
    ((Quotient.project_exact (compiled_binary _)).trans
      ((all_demands_exact s).trans (Semantic.fold_exact s).symm))

theorem finish_exact {s : Scope} {ans : Bool}
    (found : finish (attach (Latent.openFrame s)) = some ans) :
    ans = true ↔ (Semantic.fold s).Satisfiable := by
  have live : (binary s).Satisfiable := ⟨fun _ => false,compiled_zero _⟩
  have exactRepair (b : Bool) (hit : checkWithRepair
      (build (binary s),closedCatalog (build (binary s),s.2.zipIdx.map demand)) = some b) :
      b = true ↔ (Semantic.fold s).Satisfiable :=
    (checkWithRepair_exact (compiled_binary _) live hit).trans
      ((fullCatalog_exact (compiled_binary _)).trans ((all_demands_exact s).trans (Semantic.fold_exact s).symm))
  exact CanonicalResidual.BinaryTorsoPath.Mixed.orElse_sound exactRepair
    (fun _ seen => Saturation.solve_exact seen) found

theorem solve_exact {s : Scope} {b : Bool} (hit : solve s = some b) :
    b = true ↔ (Semantic.fold s).Satisfiable :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_sound
    (fun _ seen => tryQuotient_exact seen) (fun _ seen => finish_exact seen) hit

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

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange