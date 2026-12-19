import ResidualColourPaletteBoundaryGateWitnessSaturation

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 1350000

def selectRows (p : Latent.Frame) : Prepared :=
  let o := p.2
  let original := p.1.2.map demand
  let kept := Latent.reduce (o,(closedCatalog (o,original)).zipIdx,Latent.active (o,p.1.2))
  (p.1.1,o,kept.map Prod.fst)

def prepare (s : Scope) : Prepared :=
  let frame := Latent.openFrame s
  selectRows (frame,build frame.1)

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
  (attempt (WitnessSplit.prepare f)).orElse (fun _ => Generated.run f)

private theorem original_eq (f : CNF Nat) :
    f.zipIdx.map demand = f.map (fun r => r.map WitnessBinary.offer) := by
  change f.zipIdx.map ((fun r : Clause Nat => r.map WitnessBinary.offer) ∘ Prod.fst) = _
  rw [← List.map_map,List.zipIdx_map_fst]

theorem active_in_catalog (s : Scope) (o : Oracle) :
    Latent.active (o,s.2.zipIdx) ⊆ (closedCatalog (o,s.2.zipIdx.map demand)).zipIdx := by
  have original : s.2.zipIdx.map Latent.node = (s.2.zipIdx.map demand).zipIdx := by
    rw [original_eq]
    exact Latent.all_nodes _
  intro r used
  apply closedCatalog_prefix (o,s.2.zipIdx.map demand)
  rw [← original]
  exact Latent.active_subset _ used

private theorem active_clauses (s : Scope) :
    (Latent.active (build (binary s),s.2.zipIdx)).map Prod.fst = (Semantic.required s).map demand := by
  unfold Latent.active Semantic.required
  rw [List.map_map]
  rfl

theorem prepare_sublist (s : Scope) : (prepare s).2.2.Sublist (Semantic.prepare s).2.2 := by
  let o := build (binary s)
  have sub := (Latent.reduce_sublist
    (o,(closedCatalog (o,s.2.zipIdx.map demand)).zipIdx,Latent.active (o,s.2.zipIdx))).map Prod.fst
  change List.Sublist _ ((Latent.active (build (binary s),s.2.zipIdx)).map Prod.fst) at sub
  rw [active_clauses s] at sub
  exact sub

theorem prepare_eval (s : Scope) {a : Nat → Bool} (base : (binary s).eval a = true) :
    (prepare s).2.2.eval a = true ↔ (Semantic.prepare s).2.2.eval a = true := by
  let o := build (binary s)
  let start := Latent.active (o,s.2.zipIdx)
  let original : CNF Nat := s.2.zipIdx.map demand
  let all := closedCatalog (o,original)
  have targets : ∀ d ∈ all, d.eval (fun _ => false) = false := by
    apply closedCatalog_false
    intro d hd
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hd
    exact demand_zero u
  change CNF.eval a ((Latent.reduce (o,all.zipIdx,start)).map Prod.fst) = true ↔
    CNF.eval a ((Semantic.required s).map demand) = true
  rw [← active_clauses s]
  exact Latent.reduce_eval (b := binary s) (catalog := all) (active_in_catalog s o)
    (compiled_binary _) (compiled_zero _) targets base

theorem folded_scope_exact (s : Scope) : (foldedScope s).Satisfiable ↔ (Semantic.fold s).Satisfiable := by
  unfold CNF.Satisfiable
  apply exists_congr
  intro a
  change (binary s ++ (prepare s).2.2).eval a = true ↔
    (binary s ++ (Semantic.prepare s).2.2).eval a = true
  simp only [CNF.eval_append,Bool.and_eq_true]
  exact and_congr_right (prepare_eval s)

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
      List.Sublist.append (List.Sublist.refl _) (prepare_sublist s)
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
    (fun _ seen => attempt_exact seen) (fun _ seen => Generated.run_exact seen) hit

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation