import ResidualColourPaletteBoundaryGateWitnessPairPrune

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Binary)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

def prune (p : Prepared) : Prepared :=
  let indexed := p.2.2.zipIdx
  let db := rules (p.2.1,indexed)
  (p.1,p.2.1,(trim (db,indexed)).map Prod.fst)

def prepare (s : Scope) : Prepared := prune (Semantic.prepare s)

def foldedScope (s : Scope) : CNF Nat :=
  let p := prepare s
  p.1 ++ p.2.2

def foldPrepared (q : Bool × Setup) : CNF Nat :=
  if q.1 then [[]] else foldedScope (Roots.preparedScope q)

def foldCNF (f : CNF Nat) : CNF Nat := foldPrepared (WitnessSplit.prepare f)

def solve (s : Scope) : Option Bool := Semantic.solveWith (prepare s)

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else solve (Roots.preparedScope q)

def run (f : CNF Nat) : Option Bool :=
  (attempt (WitnessSplit.prepare f)).orElse (fun _ => Semantic.run f)

theorem retained_sublist (p : Prepared) : (prune p).2.2.Sublist p.2.2 := by
  have sub := (trim_sublist (rules (p.2.1,p.2.2.zipIdx),p.2.2.zipIdx)).map Prod.fst
  simpa [prune] using sub

private theorem selected_eval {rs : CNF Nat} {nodes : Indexed} (subset : nodes ⊆ rs.zipIdx) (a : Nat → Bool) :
    CNF.eval a (nodes.map Prod.fst) = true ↔ (demands nodes).eval (truth rs a) = true := by
  rw [demands_eval,CNF.eval_eq_true_iff]
  constructor
  · intro yes r hr
    exact (truth_exact a (subset hr)).trans (yes _ (List.mem_map_of_mem hr))
  · intro yes r hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact (truth_exact a (subset hu)).symm.trans (yes u hu)

theorem prune_eval {b rs : CNF Nat} (thin : Binary b) (zero : b.eval (fun _ => false) = true)
    (positive : ∀ d ∈ rs,d.eval (fun _ => false) = false) {a : Nat → Bool} (base : b.eval a = true) :
    ((prune (b,build b,rs)).2.2).eval a = true ↔ rs.eval a = true := by
  let idx := rs.zipIdx
  let db := rules (build b,idx)
  let chosen := trim (db,idx)
  have backs : idx.map Prod.fst = rs := by simp [idx]
  have sub : chosen ⊆ idx := (trim_sublist (db,idx)).subset
  have model := rules_model thin zero positive base
  have step := trim_exact (p := (db,idx)) (rules_horn _) model
  have end_ := selected_eval (rs := rs) (nodes := idx) (fun _ h => h) a
  rw [backs] at end_
  exact (selected_eval sub a).trans (step.trans end_.symm)

theorem prune_exact {b rs : CNF Nat} (thin : Binary b) (zero : b.eval (fun _ => false) = true)
    (positive : ∀ d ∈ rs,d.eval (fun _ => false) = false) :
    (b ++ (prune (b,build b,rs)).2.2).Satisfiable ↔ (b ++ rs).Satisfiable := by
  unfold CNF.Satisfiable
  apply exists_congr
  intro a
  simp only [CNF.eval_append,Bool.and_eq_true]
  exact and_congr_right (prune_eval thin zero positive)

theorem folded_scope_exact (s : Scope) : (foldedScope s).Satisfiable ↔ (Semantic.fold s).Satisfiable := by
  apply prune_exact (compiled_binary _) (compiled_zero _)
  intro d hd
  have seen : d ∈ (Semantic.required s).map demand := hd
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp seen
  exact demand_zero u

theorem foldCNF_exact (f : CNF Nat) : (foldCNF f).Satisfiable ↔ f.Satisfiable := by
  apply Iff.trans _ (Semantic.foldCNF_exact f)
  unfold foldCNF foldPrepared Semantic.foldCNF Semantic.foldPrepared
  split
  · rfl
  · exact folded_scope_exact _

theorem foldCNF_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ foldCNF f,r.length ≤ 3 := by
  intro d hd
  apply Semantic.foldCNF_width width d
  by_cases closed : (WitnessSplit.prepare f).1 = true
  · simpa [foldCNF,foldPrepared,Semantic.foldCNF,Semantic.foldPrepared,closed] using hd
  · let s := Roots.preparedScope (WitnessSplit.prepare f)
    have sub : (foldedScope s).Sublist (Semantic.fold s) :=
      List.Sublist.append (List.Sublist.refl _) (retained_sublist (Semantic.prepare s))
    have local_ : d ∈ foldedScope s := by simpa [foldCNF,foldPrepared,closed,s] using hd
    simpa [Semantic.foldCNF,Semantic.foldPrepared,closed,s] using sub.subset local_

theorem solve_exact {s : Scope} {answer : Bool} (hit : solve s = some answer) :
    answer = true ↔ (Semantic.fold s).Satisfiable := by
  have live : (binary s).Satisfiable := ⟨fun _ => false,compiled_zero _⟩
  exact (Semantic.solve_with_exact (compiled_binary _) live hit).trans (folded_scope_exact s)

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

theorem attempt_total {f : CNF Nat}
    (small : (prepare (Roots.preparedScope (WitnessSplit.prepare f))).2.2.length ≤ 2) :
    (attempt (WitnessSplit.prepare f)).isSome = true := by
  unfold attempt
  split
  · rfl
  · exact Semantic.solve_with_total small

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_sound
    (fun _ seen => attempt_exact seen) (fun _ seen => Semantic.run_exact seen) hit

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands
