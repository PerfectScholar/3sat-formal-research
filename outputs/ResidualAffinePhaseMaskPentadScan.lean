import ResidualAffinePhaseMaskPentad
import ResidualAffineBoundedOverlap

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Pentad

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Satisfiable)
open AffineClauseVolume.BoundedOverlap (tails)
open AffineRelativeBasis (holds_append)
open DenialRank (Entails)

def blocks : Nat → CNF Nat → List (CNF Nat)
  | 0, _ => [[]]
  | k+1, f => (tails f).flatMap fun p => (blocks k p.2).map (p.1::·)

private theorem blocks_cons (n : Nat) (c : Row) (f : CNF Nat) :
    blocks (n+1) (c::f) = (blocks n f).map (c::·) ++ blocks (n+1) f := by
  simp [blocks]

theorem blocks_mem {n : Nat} {f g : CNF Nat} :
    g ∈ blocks n f ↔ g.length = n ∧ g.Sublist f := by
  induction n generalizing f g with
  | zero => cases g <;> simp [blocks]
  | succ n ih =>
    induction f generalizing g with
    | nil => cases g <;> simp [blocks,tails]
    | cons c f rest =>
      rw [blocks_cons,List.mem_append]
      constructor
      · rintro (taken | skipped)
        · obtain ⟨tail,seen,rfl⟩ := List.mem_map.mp taken
          obtain ⟨size,sub⟩ := ih.mp seen
          exact ⟨by simp [size],sub.cons_cons _⟩
        · exact (rest.mp skipped).imp id (List.Sublist.cons _)
      · rintro ⟨size,sub⟩
        cases sub with
        | cons _ sub => exact Or.inr (rest.mpr ⟨size,sub⟩)
        | cons_cons _ sub => exact Or.inl (List.mem_map_of_mem (ih.mpr ⟨Nat.succ.inj size,sub⟩))

theorem blocks_count (n : Nat) (f : CNF Nat) : (blocks n f).length = f.length.choose n := by
  induction n generalizing f with
  | zero => simp [blocks]
  | succ n ih =>
    induction f with
    | nil => simp [blocks,tails]
    | cons c cs rest =>
      rw [blocks_cons,List.length_append,List.length_map,ih,rest,List.length_cons,Nat.choose_succ_succ]

def groups (q : Query) : List (CNF Nat) := blocks 5 (Quartet.pending q)

theorem groups_exact {q : Query} {f : CNF Nat} :
    f ∈ groups q ↔ f.length = 5 ∧ f.Sublist (Quartet.pending q) := blocks_mem

theorem groups_ready {q : Query} {f : CNF Nat} (used : f ∈ groups q) (c : Row) (hc : c ∈ f) :
    c ∈ q.2 ∧ Quartet.eligible (q.1,c) = true := List.mem_filter.mp ((groups_exact.mp used).2.subset hc)

def learned (q : Query) : Equations := (groups q).filterMap (fun f => inspectReady (q.1,f))

theorem learned_sound (q : Query) (a : Assignment) (model : AffineUnitPropagation.Holds q a) :
    (learned q).Holds a := by
  intro e he
  obtain ⟨f,used,hit⟩ := List.mem_filterMap.mp he
  have ready := groups_ready used
  have small (c : Row) (hc : c ∈ f) : c.length ≤ 3 := ((Quartet.eligible_exact ..).mp (ready c hc).2).1.le
  have accepts : f.eval a = true := (CNF.eval_eq_true_iff ..).mpr
    (fun c hc => (CNF.eval_eq_true_iff ..).mp model.2 c (ready c hc).1)
  exact inspectReady_sound (q := (q.1,f)) small hit a model.1 accepts

theorem learned_complete {q : Query} {f : CNF Nat} {e : Eqn} (size : f.length = 5)
    (listed : f.Sublist (Quartet.pending q))
    (on : XORSAT.Satisfiable (e::q.1)) (off : XORSAT.Satisfiable (AffineWidthTwo.negate e::q.1))
    (law : Entails q.1 f e) : ∃ g ∈ learned q, Entails q.1 f g := by
  have used : f ∈ groups q := groups_exact.mpr ⟨size,listed⟩
  have ready := groups_ready used
  obtain ⟨g,hit⟩ := Option.isSome_iff_exists.mp
    (inspectReady_complete (q := (q.1,f)) (e := e) size (fun c hc => (ready c hc).2) on off law)
  have small (c : Row) (hc : c ∈ f) : c.length ≤ 3 := ((Quartet.eligible_exact ..).mp (ready c hc).2).1.le
  exact ⟨g,List.mem_filterMap.mpr ⟨f,used,hit⟩,inspectReady_sound (q := (q.1,f)) small hit⟩

def strengthen (q : Query) : Query := (learned q ++ q.1,q.2)

theorem strengthen_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (strengthen q) a ↔ AffineUnitPropagation.Holds q a := by
  change ((learned q ++ q.1).Holds a ∧ q.2.eval a = true) ↔ AffineUnitPropagation.Holds q a
  rw [holds_append]
  exact ⟨fun ⟨⟨_,base⟩,rest⟩ => ⟨base,rest⟩,fun model => ⟨⟨learned_sound q a model,model.1⟩,model.2⟩⟩

def prepare (q : Query) : Query := strengthen (Feedback.close (Quartet.prepare q))

theorem prepare_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (prepare q) a ↔ AffineUnitPropagation.Holds q a :=
  (strengthen_exact _ a).trans ((Feedback.close_exact _ a).trans (Quartet.prepare_exact _ a))

def solve (q : Query) : Option Bool :=
  (Feedback.solve (prepare q)).orElse (fun _ => Quartet.solve q)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Satisfiable q := by
  cases found : Feedback.solve (prepare q) with
  | none => exact Quartet.solve_exact (by simpa [solve,found] using hit)
  | some answer =>
    have same : answer = b := by simpa [solve,found] using hit
    subst b
    exact (Feedback.solve_exact found).trans (exists_congr (prepare_exact q))

theorem solve_retains {q : Query} {b : Bool} (prior : Quartet.solve q = some b) : solve q = some b := by
  cases found : solve q with
  | none =>
    unfold solve at found
    cases attempt : Feedback.solve (prepare q) <;> simp [attempt,prior] at found
  | some a =>
    have same : a = true ↔ b = true := (solve_exact found).trans (Quartet.solve_exact prior).symm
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

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Pentad
