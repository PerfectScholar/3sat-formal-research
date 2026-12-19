import ResidualAffinePhaseMaskCrossing

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Crossing

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)
open DenialRank (Entails)

def groups (q : Query) : List (CNF Nat) := Pentad.blocks 8 (Quartet.pending q)

theorem groups_exact {q : Query} {f : CNF Nat} :
    f ∈ groups q ↔ f.length = 8 ∧ f.Sublist (Quartet.pending q) := Pentad.blocks_mem

theorem groups_ready {q : Query} {f : CNF Nat} (used : f ∈ groups q) (c : Row) (hc : c ∈ f) :
    c ∈ q.2 ∧ Quartet.eligible (q.1,c) = true := List.mem_filter.mp ((groups_exact.mp used).2.subset hc)

def learned (q : Query) : Equations := (groups q).flatMap (fun f => inspectReady (q.1,f))

theorem learned_sound (q : Query) (a : Assignment) (model : AffineUnitPropagation.Holds q a) :
    (learned q).Holds a := by
  intro e he
  obtain ⟨f,used,hit⟩ := List.mem_flatMap.mp he
  have ready := groups_ready used
  have accepts : f.eval a = true := (CNF.eval_eq_true_iff ..).mpr
    (fun c hc => (CNF.eval_eq_true_iff ..).mp model.2 c (ready c hc).1)
  exact inspectReady_sound (q := (q.1,f)) (fun c hc => (ready c hc).2) hit a model.1 accepts

theorem learned_recovers {q : Query} {f : CNF Nat} {e : Eqn} (size : f.length = 8)
    (listed : f.Sublist (Quartet.pending q)) (both : ∀ c ∈ f, Crosses q.1 e c)
    (sat : Satisfiable (q.1,f)) (law : Entails q.1 f e) :
    ∃ g ∈ learned q, ∀ a : Assignment, q.1.Holds a → (g.Holds a ↔ e.Holds a) := by
  have used : f ∈ groups q := groups_exact.mpr ⟨size,listed⟩
  obtain ⟨g,hit,eq⟩ := inspectReady_recovers (q := (q.1,f)) size (fun c hc => (groups_ready used c hc).2) both sat law
  exact ⟨g,List.mem_flatMap.mpr ⟨f,used,hit⟩,eq⟩

def strengthen (q : Query) : Query := (learned q ++ q.1,q.2)

theorem strengthen_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (strengthen q) a ↔ AffineUnitPropagation.Holds q a := by
  change ((learned q ++ q.1).Holds a ∧ q.2.eval a = true) ↔ AffineUnitPropagation.Holds q a
  rw [holds_append]
  exact ⟨fun ⟨⟨_,base⟩,rest⟩ => ⟨base,rest⟩,fun model => ⟨⟨learned_sound q a model,model.1⟩,model.2⟩⟩

def prepare (q : Query) : Query := strengthen (Feedback.close (Pentad.prepare q))

theorem prepare_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (prepare q) a ↔ AffineUnitPropagation.Holds q a :=
  (strengthen_exact _ a).trans ((Feedback.close_exact _ a).trans (Pentad.prepare_exact _ a))

def solve (q : Query) : Option Bool :=
  (Feedback.solve (prepare q)).orElse (fun _ => Pentad.solve q)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Satisfiable q := by
  cases found : Feedback.solve (prepare q) with
  | none => exact Pentad.solve_exact (by simpa [solve,found] using hit)
  | some answer =>
    have same : answer = b := by simpa [solve,found] using hit
    subst b
    exact (Feedback.solve_exact found).trans (exists_congr (prepare_exact q))

theorem solve_retains {q : Query} {b : Bool} (prior : Pentad.solve q = some b) : solve q = some b := by
  cases found : solve q with
  | none =>
    unfold solve at found
    cases attempt : Feedback.solve (prepare q) <;> simp [attempt,prior] at found
  | some a =>
    have same : a = true ↔ b = true := (solve_exact found).trans (Pentad.solve_exact prior).symm
    cases a <;> cases b <;> simp_all

def solveCNF (f : CNF Nat) : Option Bool := solve (MinimumClause.ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) : b = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (exists_congr (MinimumClause.ofCNF_exact f))

def tryMask (p : Probe) : Option Bool := solve (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (hit : tryMask p = some b) : b = true ↔ HasMask p :=
  (solve_exact hit).trans (compileMixed_exact p)

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  unfold prune
  split
  · rename_i checked
    exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp checked)).mp rfl)
  · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Crossing
