import ResidualConditionalPairParityClosureNative

/-! Merge the saturated conditional pair frames before selecting a width
for the result. The intersection of their affine consequences can contain
relations of greater arity than any row offered by either pair scanner. -/
namespace CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.AffineHull

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive (pinState_holds)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference (Nested)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded
open AffineRelativeBasis (holds_append)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_sound)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_sound)

set_option maxRecDepth 8600
set_option maxHeartbeats 2050000

def common (p : Query × Nat) : Equations :=
  let views := frames p
  Envelope.join (pair views.1 views.2)

def harvest (q : Query) : Equations := q.2.distinctVars.flatMap fun u => common (q,u)

def strengthen (q : Query) : Query :=
  (Envelope.compressFrame (harvest q ++ q.1),q.2)

def solve (q : Query) : Option Bool := Ternary.Closure.decide (strengthen q)

def run (f : CNF Nat) : Option Bool :=
  (Ternary.Closure.run f).orElse fun _ => solve ([],f)

theorem common_exact (q : Query) (u : Nat) (G : Equations) :
    Nested G (common (q,u)) ↔ Nested G (frames (q,u)).1 ∧ Nested G (frames (q,u)).2 := by
  refine ⟨fun entail => ⟨?_,?_⟩,fun ⟨left,right⟩ => ?_⟩
  · exact fun a on => entail a (Envelope.join_contains _ a ((Envelope.pair_support ..).mpr (.inl on)))
  · exact fun a on => entail a (Envelope.join_contains _ a ((Envelope.pair_support ..).mpr (.inr on)))
  · exact Envelope.join_least fun a nz => ((Envelope.pair_support ..).mp nz).elim (left a) (right a)

theorem frame_pin {q : Query} {u : Nat} {b : Bool} {a : Assignment}
    (on : (Feedback.snapshot (slice q u b)).1.Holds a) : a u = b ∧ q.1.Holds a :=
  (pinState_holds q u b a).mp ((holds_append ..).mp on).2

theorem common_model {q : Query} (u : Nat) {a : Assignment}
    (model : AffineUnitPropagation.Holds q a) : (common (q,u)).Holds a := by
  apply Envelope.join_contains
  apply (Envelope.pair_support ..).mpr
  cases bit : a u with
  | false =>
    exact .inl (((Feedback.snapshot_exact _ a).mpr ((slice_exact q u false a).mpr ⟨model,bit⟩)).1)
  | true =>
    exact .inr (((Feedback.snapshot_exact _ a).mpr ((slice_exact q u true a).mpr ⟨model,bit⟩)).1)

theorem strengthen_board_exact (q : Query) (a : Assignment) :
    (strengthen q).1.Holds a ↔ (harvest q).Holds a ∧ q.1.Holds a :=
  (Envelope.compressFrame_exact _ _).trans (holds_append ..)

theorem strengthen_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (strengthen q) a ↔ AffineUnitPropagation.Holds q a := by
  change ((strengthen q).1.Holds a ∧ q.2.eval a = true) ↔ _
  rw [strengthen_board_exact]
  refine ⟨fun h => ⟨h.1.2,h.2⟩,fun model => ⟨⟨?_,model.1⟩,model.2⟩⟩
  intro e used
  obtain ⟨u,_,fromAnchor⟩ := List.mem_flatMap.mp used
  exact common_model u model e fromAnchor

theorem common_keeps_match {q : Query} {u : Nat} {t : Target}
    (certified : matched (frames (q,u),t) = true) : Nested [ternaryRow u t] (common (q,u)) := by
  obtain ⟨negative,positive⟩ := Bool.and_eq_true_iff.mp certified
  apply (common_exact q u _).mpr
  constructor
  · intro a on
    have pin := (frame_pin (q := q) (u := u) (b := false) on).1
    have pair := (Feedback.parityRow_exact a t).mp (Feedback.known_sound negative on)
    intro e he
    obtain rfl := List.mem_singleton.mp he
    simpa [ternaryRow,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false,pin] using pair
  · intro a on
    have pin := (frame_pin (q := q) (u := u) (b := true) on).1
    have pair := (Feedback.parityRow_exact a (t.1,!t.2)).mp (Feedback.known_sound positive on)
    change (a t.1.1 ^^ a t.1.2) = !t.2 at pair
    intro e he
    obtain rfl := List.mem_singleton.mp he
    simp [ternaryRow,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false,pin,pair]

theorem strengthen_keeps_ternary (q : Query) : Nested (Ternary.harvest q) (strengthen q).1 := by
  intro a board e used
  obtain ⟨u,here,found⟩ := List.mem_flatMap.mp used
  obtain ⟨t,checked,rfl⟩ := List.mem_map.mp found
  have all := (strengthen_board_exact q a).mp board
  have one : (common (q,u)).Holds a := fun r hr => all.1 _ (List.mem_flatMap.mpr ⟨u,here,hr⟩)
  exact common_keeps_match (List.mem_filter.mp checked).2 a one _ (List.mem_singleton_self _)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q :=
  (Ternary.Closure.decide_exact hit).trans (exists_congr (strengthen_exact q))

theorem run_exact {f : CNF Nat} {b : Bool} (found : run f = some b) :
    b = true ↔ f.Satisfiable := by
  apply orElse_sound (fun _ h => Ternary.Closure.run_exact h) ?_ found
  intro _ hit
  refine (solve_exact (q := ([],f)) hit).trans ⟨?_,?_⟩
  · rintro ⟨a,_,model⟩
    exact ⟨a,model⟩
  · rintro ⟨a,model⟩
    exact ⟨a,by simp [AffineSystem.Holds],model⟩

end CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.AffineHull
