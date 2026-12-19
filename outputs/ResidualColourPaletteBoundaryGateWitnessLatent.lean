import ResidualColourPaletteBoundaryGateWitnessPairDemandsSolver

/-! Keep the original row identifiers in the Horn theory even when the
unary cover has removed some rows from the list of required hypotheses. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Binary)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 1950000

abbrev Board := Oracle × Indexed × Indexed
abbrev Frame := (CNF Nat × Indexed) × Oracle

def node (r : Row) : Row := (demand r,r.2)

def active (p : Oracle × Indexed) : Indexed :=
  (minimal (entails p.1) p.2).map node

def reduce (p : Board) : Indexed := trim (rules (p.1,p.2.1),p.2.2)

def selectRows (p : Frame) : Prepared :=
  let o := p.2
  let kept := reduce (o,p.1.2.map node,active (o,p.1.2))
  (p.1.1,o,kept.map Prod.fst)

def openFrame (s : Scope) : CNF Nat × Indexed :=
  let seed : Seed := (s.1,s.2.zipIdx)
  (compiled (seed,arcs seed),seed.2)

def prepare (s : Scope) : Prepared :=
  let frame := openFrame s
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
  (attempt (WitnessSplit.prepare f)).orElse (fun _ => PairDemands.run f)

theorem active_subset (p : Oracle × Indexed) : active p ⊆ p.2.map node := by
  intro u hu
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact List.mem_map_of_mem (minimal_subset _ _ hr)

theorem reduce_sublist (p : Board) : (reduce p).Sublist p.2.2 := trim_sublist _

theorem reduce_irredundant {p : Board} {r : Row} (kept : r ∈ reduce p) :
    droppable ((rules (p.1,p.2.1),reduce p),r) = false :=
  trim_irredundant (rules_horn _) kept

private theorem evalSelected {catalog : CNF Nat} {rows : Indexed}
    (sub : rows ⊆ catalog.zipIdx) (a : Nat → Bool) :
    CNF.eval a (rows.map Prod.fst) = true ↔ (demands rows).eval (truth catalog a) = true := by
  rw [demands_eval,CNF.eval_eq_true_iff]
  constructor
  · intro yes r hr
    exact (truth_exact a (sub hr)).trans (yes _ (List.mem_map_of_mem hr))
  · intro yes r hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact (truth_exact a (sub hu)).symm.trans (yes u hu)

theorem reduce_eval {b catalog : CNF Nat} {start : Indexed}
    (sub : start ⊆ catalog.zipIdx) (thin : Binary b) (zero : b.eval (fun _ => false) = true)
    (targets : ∀ d ∈ catalog,d.eval (fun _ => false) = false) {a : Nat → Bool}
    (base : b.eval a = true) :
    CNF.eval a ((reduce (build b,catalog.zipIdx,start)).map Prod.fst) = true ↔
      CNF.eval a (start.map Prod.fst) = true := by
  let db := rules (build b,catalog.zipIdx)
  have model := rules_model thin zero targets base
  have same := trim_exact (p := (db,start)) (rules_horn _) model
  let p : Board := (build b,catalog.zipIdx,start)
  have reduced : reduce p ⊆ catalog.zipIdx := fun r hr => sub ((reduce_sublist p).subset hr)
  exact (evalSelected reduced a).trans (same.trans (evalSelected sub a).symm)

theorem all_nodes (f : CNF Nat) : f.zipIdx.map node = (f.map fun r => r.map WitnessBinary.offer).zipIdx := by
  change f.zipIdx.map (Prod.map (fun r => r.map WitnessBinary.offer) id) = _
  exact List.map_zipIdx

private theorem active_clauses (s : Scope) :
    (active (build (binary s),s.2.zipIdx)).map Prod.fst = (Semantic.required s).map demand := by
  unfold active Semantic.required
  rw [List.map_map]
  rfl

theorem prepare_sublist (s : Scope) : (prepare s).2.2.Sublist (Semantic.prepare s).2.2 := by
  let o := build (binary s)
  have sub := (reduce_sublist (o,s.2.zipIdx.map node,active (o,s.2.zipIdx))).map Prod.fst
  change List.Sublist _ ((active (build (binary s),s.2.zipIdx)).map Prod.fst) at sub
  rw [active_clauses s] at sub
  exact sub

theorem prepare_eval (s : Scope) {a : Nat → Bool} (base : (binary s).eval a = true) :
    (prepare s).2.2.eval a = true ↔ (Semantic.prepare s).2.2.eval a = true := by
  let o := build (binary s)
  let all : CNF Nat := s.2.map fun r => r.map WitnessBinary.offer
  have full : s.2.zipIdx.map node = all.zipIdx := all_nodes s.2
  have sub : active (o,s.2.zipIdx) ⊆ all.zipIdx := full ▸ active_subset _
  have targets : ∀ d ∈ all,d.eval (fun _ => false) = false := by
    intro d hd
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hd
    exact demand_zero (u,0)
  change CNF.eval a ((reduce (o,s.2.zipIdx.map node,active (o,s.2.zipIdx))).map Prod.fst) = true ↔
    CNF.eval a ((Semantic.required s).map demand) = true
  rw [full]
  rw [← active_clauses s]
  exact reduce_eval (b := binary s) (catalog := all) sub (compiled_binary _) (compiled_zero _) targets base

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
    (fun _ seen => attempt_exact seen) (fun _ seen => PairDemands.run_exact seen) hit

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent