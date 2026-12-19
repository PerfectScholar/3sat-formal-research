import ResidualAffinePhaseMaskDenialAntichain
import ResidualAffineBoundedOverlap

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialAntichain

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Satisfiable)

def SameDenial (F : Equations) (c d : Row) : Prop := Dominates F c d ∧ Dominates F d c

theorem equal_of_dominates {F : Equations} {f : CNF Nat} {c d : Row} (anti : Antichain F f)
    (hc : c ∈ f) (hd : d ∈ f) (dominance : Dominates F c d) : c = d := by
  induction f with
  | nil => simp at hc
  | cons r rs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp anti
    rcases List.mem_cons.mp hc with sameC | laterC <;> rcases List.mem_cons.mp hd with sameD | laterD
    · exact sameC.trans sameD.symm
    · rw [sameC] at dominance
      exact ((first d laterD).1 dominance).elim
    · rw [sameD] at dominance
      exact ((first c laterC).2 dominance).elim
    · exact ih tail laterC laterD

theorem survivor_maximal {q : Query} {c d : Row} (kept : c ∈ (contract q).2)
    (input : d ∈ q.2) (above : Dominates q.1 d c) : SameDenial q.1 c d := by
  obtain ⟨r,hr,over⟩ := (contract_invariant q).1 d input
  have same := equal_of_dominates (contract_invariant q).2 hr kept (dominates_trans over above)
  exact ⟨same ▸ over,above⟩

theorem same_classes {F : Equations} {f g : CNF Nat}
    (samePool : ∀ c : Row, c ∈ f ↔ c ∈ g) {c : Row} (kept : c ∈ (contract (F,f)).2) :
    ∃! d, d ∈ (contract (F,g)).2 ∧ SameDenial F c d := by
  have original := (contract_sublist (F,f)).subset kept
  obtain ⟨d,hd,above⟩ := (contract_invariant (F,g)).1 c ((samePool c).mp original)
  have whole := (contract_sublist (F,g)).subset hd
  have both := survivor_maximal (q := (F,f)) kept ((samePool d).mpr whole) above
  refine ⟨d,⟨hd,both⟩,?_⟩
  rintro e ⟨he,eq⟩
  exact equal_of_dominates (contract_invariant (F,g)).2 he hd (dominates_trans eq.2 both.1)

theorem contract_minimum {F : Equations} {f g : CNF Nat} (fromInput : g ⊆ f)
    (covers : ∀ c ∈ f, ∃ d ∈ g, Dominates F d c) : (contract (F,f)).2.length ≤ g.length := by
  classical
  let kept := (contract (F,f)).2
  have anti : Antichain F kept := (contract_invariant (F,f)).2
  have nodup : kept.Nodup := by
    apply anti.imp
    intro c d h eq
    subst d
    exact h.1 (dominates_refl F c)
  have selection (c : ↥kept.toFinset) : ∃ d ∈ g, Dominates F d c.1 :=
    covers c.1 ((contract_sublist (F,f)).subset (List.mem_toFinset.mp c.2))
  let chooseRow (c : ↥kept.toFinset) : ↥g.toFinset :=
    ⟨(selection c).choose,List.mem_toFinset.mpr (selection c).choose_spec.1⟩
  have distinct : Function.Injective chooseRow := by
    intro a b same
    have inInput := fromInput (List.mem_toFinset.mp (chooseRow a).2)
    obtain ⟨r,hr,outer⟩ := (contract_invariant (F,f)).1 _ inInput
    have first : Dominates F (chooseRow a).1 a.1 := (selection a).choose_spec.2
    have second : Dominates F (chooseRow a).1 b.1 := by
      rw [same]
      exact (selection b).choose_spec.2
    have one := equal_of_dominates anti hr (List.mem_toFinset.mp a.2) (dominates_trans outer first)
    have two := equal_of_dominates anti hr (List.mem_toFinset.mp b.2) (dominates_trans outer second)
    exact Subtype.ext (one.symm.trans two)
  have bound := Fintype.card_le_of_injective chooseRow distinct
  rw [Fintype.card_coe,Fintype.card_coe,List.toFinset_card_of_nodup nodup] at bound
  exact bound.trans (List.toFinset_card_le g)

def prepare (q : Query) : Query :=
  contract (Feedback.close (Crossing.prepare (contract q)))

theorem prepare_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (prepare q) a ↔ AffineUnitPropagation.Holds q a :=
  (contract_exact _ a).trans ((Feedback.close_exact _ a).trans ((Crossing.prepare_exact _ a).trans (contract_exact q a)))

def attempt (q : Query) : Option Bool :=
  (AffineClauseVolume.BoundedOverlap.solve q).orElse (fun _ => Feedback.solve q)

theorem attempt_exact {q : Query} {b : Bool} (hit : attempt q = some b) : b = true ↔ Satisfiable q := by
  cases direct : AffineClauseVolume.BoundedOverlap.solve q with
  | none => exact Feedback.solve_exact (by simpa [attempt,direct] using hit)
  | some answer =>
    have same : answer = b := by simpa [attempt,direct] using hit
    subst b
    exact AffineClauseVolume.BoundedOverlap.solve_exact direct

def solve (q : Query) : Option Bool :=
  (attempt (prepare q)).orElse (fun _ => Crossing.solve q)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Satisfiable q := by
  cases direct : attempt (prepare q) with
  | none => exact Crossing.solve_exact (by simpa [solve,direct] using hit)
  | some answer =>
    have same : answer = b := by simpa [solve,direct] using hit
    subst b
    exact (attempt_exact direct).trans (exists_congr (prepare_exact q))

theorem solve_retains {q : Query} {b : Bool} (prior : Crossing.solve q = some b) : solve q = some b := by
  cases found : solve q with
  | none =>
    unfold solve at found
    cases direct : attempt (prepare q) <;> simp [direct,prior] at found
  | some a =>
    have same : a = true ↔ b = true := (solve_exact found).trans (Crossing.solve_exact prior).symm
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

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialAntichain
