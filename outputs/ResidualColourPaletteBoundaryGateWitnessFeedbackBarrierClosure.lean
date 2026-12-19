import ResidualColourPaletteBoundaryGateWitnessFeedbackBarrier
import ResidualAffinePhaseMaskGramAlternationGuardedMatchingBarrier

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.Barrier

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (vertices build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 8500
set_option maxHeartbeats 2750000

namespace Matching
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Envelope

def At (f : CNF Nat) (x : Lit) : Prop :=
  x.1 ∉ (thinPart (projected f x)).vars ∧
    MatchingBarrier.Matching (thinPart (projected f x)) ∧ Unsupported f x

theorem free {f : CNF Nat} {x : Lit} (shape : At f x) : Free f x := by
  intro t allowed
  have consistent (same : x.1 = t.1) : x.2 = t.2 := by
    rcases x with ⟨v,b⟩
    rcases t with ⟨w,c⟩
    change v = w at same
    subst w
    cases b <;> cases c <;> simp_all [Std.Sat.Literal.negate]
  exact MatchingBarrier.matching_extends_pin shape.2.1 shape.1 consistent

end Matching

def Shape (f : CNF Nat) : Prop :=
  Taut (thinPart f) ∧ ∀ x ∈ vertices f,Free f x ∧ Unsupported f x

theorem shape_of_matching {f : CNF Nat} (thin : thinPart f = [])
    (shape : ∀ x ∈ vertices f,Matching.At f x) : Shape f := by
  refine ⟨by intro a; simp [thin],fun x here => ?_⟩
  have geo := shape x here
  exact ⟨Matching.free geo,geo.2.2⟩

private theorem identity_taut (x : Lit) (a : Nat → Bool) : (learnedRow (x,x)).eval a = true := by
  by_cases holds : a x.1 = x.2
  · simp [learnedRow,Clause.eval_cons,Literal.eval,holds]
  · have neg := (holds_negate a x).mpr holds
    simp [learnedRow,Clause.eval_cons,Literal.eval,neg]

private theorem background_taut_of_pending {f : CNF Nat} {pending : Pending}
    (base : Taut (thinPart f)) (keep : ∀ e ∈ catalogue f,e.1 ≠ e.2 → e ∈ pending) :
    Taut (background (f,pending)) := by
  intro a
  simp only [background,CNF.eval_append,Bool.and_eq_true]
  refine ⟨base a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r fromLearned
  obtain ⟨e,inCat,done,rfl⟩ := learned_exact.mp fromLearned
  have eq := not_not.mp (fun diff => done (keep e inCat diff))
  rcases e with ⟨x,t⟩
  change x = t at eq
  subst t
  exact identity_taut x a

theorem rounds_retain_nontrivial {f : CNF Nat} (shape : Shape f) (i : Nat) :
    ∀ e ∈ catalogue f,e.1 ≠ e.2 → e ∈ (step f)^[i] (catalogue f) := by
  induction i with
  | zero => exact fun _ h _ => h
  | succ i ih =>
    intro e cat diff
    rw [Function.iterate_succ_apply']
    let pending := (step f)^[i] (catalogue f)
    have no : certified (tables (input (f,pending)),e) ≠ true := by
      intro yes
      obtain ⟨hx,force⟩ := certified_exact.mp yes
      have thin := background_binary (f,pending)
      have every := background_taut_of_pending shape.1 ih
      have exactPin := terminal_forces_only_pin (t := e.2) thin every (shape.2 e.1 hx).1
      exact diff (exactPin.mp force).symm
    change e ∈ step f pending
    refine List.mem_filter.mpr ⟨ih e cat diff,?_⟩
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr no

theorem snapshot_taut {f : CNF Nat} (shape : Shape f) : Taut (snapshot f) := by
  rw [snapshot,fastClose_exact]
  exact background_taut_of_pending shape.1 (rounds_retain_nontrivial shape _)

theorem snapshot_only_diagonal {f : CNF Nat} (shape : Shape f) {e : Edge}
    (inCat : e ∈ catalogue f) (completed : e ∉ fastClose f) : e.1 = e.2 := by
  apply not_not.mp
  intro unequal
  apply completed
  rw [fastClose_exact]
  exact rounds_retain_nontrivial shape _ e inCat unequal

private theorem alphabet_vertices {f : CNF Nat} {t : Lit} (seen : t ∈ alphabet f) :
    t ∈ vertices f := by
  obtain ⟨r,used,there⟩ := List.mem_flatten.mp (alphabet_exact.mp seen)
  exact (GuardImplicationTable.vertices_mem f t).mpr (CNF.mem_vars.mpr ⟨r,used,t.2,there⟩)

private theorem rows_nonempty {f : CNF Nat} (valid : Taut (thinPart f)) {r : Clause Nat}
    (h : r ∈ f) : r ≠ [] := by
  rintro rfl
  have empty : [] ∈ thinPart f := List.mem_filter.mpr ⟨h,rfl⟩
  have impossible := (CNF.eval_eq_true_iff ..).mp (valid (fun _ => false)) _ empty
  contradiction

theorem input_none_of_shape {f b : CNF Nat} (shape : Shape f) (thin : Binary b) (taut : Taut b) :
    solveInput ((b,build b),f) = none := by
  let q : Input := ((b,build b),f)
  have noVerdict {t : Lit} (live : t ∈ alphabet f) : answer (q,t) = none := by
    obtain ⟨free,extra⟩ := shape.2 t (alphabet_vertices live)
    exact answer_none thin taut free extra
  have noPos : positive (reports q) ≠ true := by
    intro hit
    obtain ⟨t,live,yes⟩ := positive_exact.mp hit
    rw [noVerdict live] at yes
    contradiction
  have noBlocked : blocked (reports q,f) ≠ true := by
    intro hit
    obtain ⟨r,used,hits⟩ := List.any_eq_true.mp hit
    cases r with
    | nil => exact rows_nonempty shape.1 used rfl
    | cons t tail =>
      have found : dead (reports q) t = true := List.all_eq_true.mp hits _ List.mem_cons_self
      obtain ⟨live,verdict⟩ := dead_exact.mp found
      rw [noVerdict live] at verdict
      contradiction
  change conclude (reports q,f) = none
  rw [conclude,ite_eq_right noPos,ite_eq_right noBlocked]

theorem independent_declines {f : CNF Nat} (shape : Shape f) :
    ConditionalBinary.direct f = none :=
  input_none_of_shape shape (thinPart_binary f) shape.1

theorem feedback_declines {f : CNF Nat} (shape : Shape f) : Feedback.solve f = none := by
  have thin : Binary (snapshot f) := background_binary (f,fastClose f)
  have taut := snapshot_taut shape
  have good : (build (snapshot f)).1 ≠ true := by
    intro bad
    exact (GuardImplicationTable.conflict_exact thin).mp bad ⟨fun _ => false,taut _⟩
  change (if (build (snapshot f)).1 then some false
    else solveInput ((snapshot f,build (snapshot f)),f)) = none
  rw [ite_eq_right good]
  exact input_none_of_shape shape thin taut

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.Barrier
