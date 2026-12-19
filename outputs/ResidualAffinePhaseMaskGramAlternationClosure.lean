import ResidualAffinePhaseMaskGramAlternationRunNative
import ResidualAffinePhaseMaskRankOneCore

/-! Restriction by an affine frame commutes with alternating difference.
An exact affine clause deletion therefore preserves every representable
prefix of the remaining stream. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Closure

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineRelativeBasis (holds_append)

def restrict (F : Equations) (xs : Levels) : Levels := xs.map (F ++ ·)

theorem restrict_length (F : Equations) (xs : Levels) :
    (restrict F xs).length = xs.length := List.length_map _

theorem restrict_exact (F : Equations) (xs : Levels) (a : Assignment) :
    alternates (restrict F xs) a ↔ F.Holds a ∧ alternates xs a := by
  induction xs with
  | nil => simp [restrict,alternates]
  | cons H xs ih =>
    change ((F ++ H).Holds a ∧ ¬ alternates (restrict F xs) a) ↔
      F.Holds a ∧ H.Holds a ∧ ¬ alternates xs a
    rw [holds_append,ih]
    tauto

theorem filter_prefix_transport {q t : Query} {keep : Row → Bool}
    (body : t.2 = q.2.filter keep)
    (removed : ∀ a : Assignment, t.1.Holds a →
      ∀ c ∈ q.2, keep c = false → c.eval a = true)
    {after : CNF Nat} (pre : after <+: t.2) :
    ∃ before : CNF Nat, before <+: q.2 ∧ before.filter keep = after ∧
      ∀ a : Assignment, t.1.Holds a → (after.eval a = true ↔ before.eval a = true) := by
  rw [body] at pre
  obtain ⟨before,old,filtered⟩ := List.prefix_filter_iff.mp pre
  refine ⟨before,old,filtered.symm,fun a on => ?_⟩
  rw [filtered]
  refine ⟨fun fromKeep => (CNF.eval_eq_true_iff ..).mpr fun c mem => ?_,fun all => ?_⟩
  · cases h : keep c with
    | false => exact removed a on c (old.subset mem) h
    | true => exact (CNF.eval_eq_true_iff ..).mp fromKeep c (List.mem_filter.mpr ⟨mem,h⟩)
  · exact (CNF.eval_eq_true_iff ..).mpr fun c mem =>
      (CNF.eval_eq_true_iff ..).mp all c (List.mem_filter.mp mem).1

theorem filtered_inherits {q t : Query} {keep : Row → Bool}
    (body : t.2 = q.2.filter keep)
    (frame : ∀ a : Assignment, t.1.Holds a → q.1.Holds a)
    (removed : ∀ a : Assignment, t.1.Holds a →
      ∀ c ∈ q.2, keep c = false → c.eval a = true)
    (ready : PrefixRepresentable q) : PrefixRepresentable t := by
  intro after pre notEmpty
  obtain ⟨before,old,filtered,eval⟩ := filter_prefix_transport body removed pre
  have start : before ≠ [] := fun empty => notEmpty (by simpa [empty] using filtered.symm)
  obtain ⟨xs,rep⟩ := ready before old start
  refine ⟨restrict t.1 xs,fun a => ?_⟩
  rw [restrict_exact,rep]
  exact and_congr_right fun on =>
    ⟨fun h => (eval a on).mpr h.2,fun h => ⟨frame a on,(eval a on).mp h⟩⟩

open RankOneClosure (inspect close)

theorem step_filter (q : Query) :
    (RankOneClosure.step q).2 = q.2.filter (fun c => (inspect (q.1,c)).isNone) := by
  simp [RankOneClosure.step,RankOneClosure.pending,RankOneClosure.tagged,List.filter_map,List.map_map,
    Function.comp_def]

theorem step_inherits {q : Query} (ready : PrefixRepresentable q) :
    PrefixRepresentable (RankOneClosure.step q) := by
  refine filtered_inherits (step_filter q) (fun _ => RankOneClosure.step_board) ?_ ready
  intro a on c mem rejected
  apply RankOneClosure.step_removed on mem
  intro retained
  have absent := (RankOneClosure.pending_mem.mp retained).2
  simp [absent] at rejected

theorem iterate_inherits {q : Query} (ready : PrefixRepresentable q) (n : Nat) :
    PrefixRepresentable (RankOneClosure.step^[n] q) := by
  induction n with
  | zero => exact ready
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_inherits ih

theorem close_inherits {q : Query} (ready : PrefixRepresentable q) :
    PrefixRepresentable (close q) := iterate_inherits ready _

def decide (q : Query) : Option Bool := decideQuery (close q)

theorem decide_iff (q : Query) : (∃ b, decide q = some b) ↔ PrefixRepresentable (close q) :=
  decideQuery_iff _

theorem decide_exact {q : Query} {b : Bool} (hit : decide q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q :=
  (decideBounded_exact (show decideBounded (capFor (close q)) (close q) = some b from hit)).trans
    (exists_congr (RankOneClosure.close_exact q))

theorem decide_retains {q : Query} {b : Bool} (old : decideQuery q = some b) : decide q = some b := by
  have ready := close_inherits ((decideQuery_iff q).mp ⟨b,old⟩)
  obtain ⟨answer,hit⟩ := (decide_iff q).mpr ready
  have same : answer = b :=
    Bool.eq_iff_iff.mpr ((decide_exact hit).trans
      (decideBounded_exact (show decideBounded (capFor q) q = some b from old)).symm)
  exact same ▸ hit

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Closure
