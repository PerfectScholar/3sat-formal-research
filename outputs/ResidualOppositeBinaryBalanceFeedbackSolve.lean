import ResidualOppositeBinaryBalanceFeedback
import ResidualColourPaletteBoundaryGateWitnessBinaryFeedbackNative

namespace CanonicalResidual.OppositeBinaryBalance.Feedback

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_sound)

set_option maxRecDepth 8300
set_option maxHeartbeats 2550000

def closedRows (q : Query) : Query := RankOneClosure.close (snapshot q)

def decide (q : Query) : Option Bool :=
  let compact := closedRows q
  if XORSAT.solve compact.1 then SeedBinary.solve compact else some false

def run (f : CNF Nat) : Option Bool :=
  (CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.run f).orElse fun _ => decide ([],f)

theorem closedRows_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (closedRows q) a ↔ AffineUnitPropagation.Holds q a :=
  (RankOneClosure.close_exact _ a).trans (snapshot_exact q a)

theorem decide_exact {q : Query} {out : Bool} (hit : decide q = some out) :
    out = true ↔ AffineClauseVolume.Satisfiable q := by
  by_cases live : XORSAT.solve (closedRows q).1 = true
  · have answer : SeedBinary.solve (closedRows q) = some out := by
      simpa [decide,live] using hit
    exact (SeedBinary.solve_exact answer).trans (exists_congr (closedRows_exact q))
  · have result : false = out := Option.some.inj (by simpa [decide,live] using hit)
    rw [← result]
    exact iff_of_false (by decide) (by
      rintro ⟨a,model⟩
      exact live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,((closedRows_exact q a).mpr model).1⟩))

theorem run_exact {f : CNF Nat} {out : Bool} (hit : run f = some out) :
    out = true ↔ f.Satisfiable := by
  apply orElse_sound (fun _ h => CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.run_exact h) ?_ hit
  intro val found
  refine (decide_exact (q := ([],f)) found).trans ?_
  constructor
  · rintro ⟨a,_ ,eval⟩
    exact ⟨a,eval⟩
  · rintro ⟨a,eval⟩
    exact ⟨a,by simp [AffineSystem.Holds],eval⟩

theorem preserves_previous_answer {f : CNF Nat} {out : Bool}
    (hit : CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.run f = some out) : run f = some out := by
  simp [run,hit]

private theorem board_iter_before (q : Query) {a : Assignment} (i : Nat)
    (model : ((RankOneClosure.step)^[i] q).1.Holds a) : q.1.Holds a := by
  induction i with
  | zero => exact model
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at model
    exact ih (RankOneClosure.step_board model)

theorem rankOne_conflict_of_local_clash {q : Query} {r s : Clause Nat}
    (rUsed : r ∈ q.2) (sUsed : s ∈ q.2)
    (rLocal : RankOneClosure.Local q.1 r)
    (sLocal : RankOneClosure.Local q.1 s)
    (incompatible : ∀ a : Assignment,q.1.Holds a → r.eval a = true → s.eval a = true → False) :
    ¬ XORSAT.Satisfiable (RankOneClosure.close q).1 := by
  have limited : 0 < q.2.length :=
    List.length_pos_iff.mpr (fun h => by rw [h] at rUsed; exact List.not_mem_nil rUsed)
  have removedR : r ∉ (RankOneClosure.step q).2 := by
    intro h
    have pending := (RankOneClosure.pending_mem.mp h).2
    have ref := RankOneClosure.inspect_complete rLocal
    rw [pending] at ref
    contradiction
  have removedS : s ∉ (RankOneClosure.step q).2 := by
    intro h
    have pending := (RankOneClosure.pending_mem.mp h).2
    have ref := RankOneClosure.inspect_complete sLocal
    rw [pending] at ref
    contradiction
  rintro ⟨a,model⟩
  obtain ⟨i,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt limited)
  change ((RankOneClosure.step)^[q.2.length] q).1.Holds a at model
  rw [eq,Function.iterate_succ_apply] at model
  have front := board_iter_before (RankOneClosure.step q) i model
  exact incompatible a (RankOneClosure.step_board front)
    (RankOneClosure.step_removed front rUsed removedR) (RankOneClosure.step_removed front sUsed removedS)

theorem decide_of_local_clash {q : Query} {r s : Clause Nat}
    (rUsed : r ∈ q.2) (sUsed : s ∈ q.2)
    (rLocal : RankOneClosure.Local (snapshot q).1 r)
    (sLocal : RankOneClosure.Local (snapshot q).1 s)
    (incompatible : ∀ a : Assignment,(snapshot q).1.Holds a → r.eval a = true → s.eval a = true → False) :
    decide q = some false := by
  have impossible : ¬ XORSAT.Satisfiable (closedRows q).1 :=
    rankOne_conflict_of_local_clash (q := snapshot q) rUsed sUsed rLocal sLocal incompatible
  have no := Bool.eq_false_iff.mpr (fun alive => impossible ((XORSAT.solve_eq_true_iff _).mp alive))
  simp [decide,no]

def monochromeRow (u v w : Nat) (s : Bool) : Clause Nat := [(u,s),(v,s),(w,s)]

theorem agrees_of_parity {a : Assignment} {u v : Nat}
    (model : (parityRow ((u,v),false)).Holds a) : a u = a v := by
  have same := (parityRow_exact a ((u,v),false)).mp model
  cases h : a u <;> cases k : a v <;> simp_all

private theorem monochrome_eval {q : Query} {u v w : Nat} {a : Assignment}
    (left : parityRow ((u,v),false) ∈ (snapshot q).1)
    (right : parityRow ((u,w),false) ∈ (snapshot q).1)
    (board : (snapshot q).1.Holds a) (bit : Bool) :
    (monochromeRow u v w bit).eval a = true ↔ a u = bit := by
  have vEq := agrees_of_parity (board _ left)
  have wEq := agrees_of_parity (board _ right)
  simp [monochromeRow,Clause.eval_cons,Literal.eval,← vEq,← wEq]

theorem decide_of_collapsed_nae {q : Query} {u v w : Nat}
    (first : parityRow ((u,v),false) ∈ (snapshot q).1)
    (second : parityRow ((u,w),false) ∈ (snapshot q).1)
    (positive : monochromeRow u v w true ∈ q.2) (negative : monochromeRow u v w false ∈ q.2) :
    decide q = some false := by
  have localRow (bit : Bool) : RankOneClosure.Local (snapshot q).1 (monochromeRow u v w bit) := by
    refine ⟨⟨[u],bit⟩,fun a board => ?_⟩
    rw [monochrome_eval first second board]
    simp [AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]
  apply decide_of_local_clash positive negative (localRow true) (localRow false)
  intro a board pos neg
  have one := (monochrome_eval first second board true).mp pos
  have zero := (monochrome_eval first second board false).mp neg
  exact Bool.false_ne_true (zero.symm.trans one)

end CanonicalResidual.OppositeBinaryBalance.Feedback
