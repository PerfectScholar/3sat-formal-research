import ResidualConditionalPartitionParity

namespace CanonicalResidual.ConditionalPartitionParity

open Cslib.Logic.PL

def Balanced (s : Switch) (names : List Nat) : Prop :=
  ∀ b t,tally names (move (atPhase s b) t) = false

def phaseValue (s : Switch) (names : List Nat) (b : Bool) : Bool :=
  tally names (base (atPhase s b))

def attach (g : Nat) (names : List Nat) (withGuard : Bool) (rhs : Bool) : Row :=
  ⟨if withGuard then g :: names else names,rhs⟩

def liftMask (p : Switch × List Nat) : Row :=
  let left := phaseValue p.1 p.2 false
  let right := phaseValue p.1 p.2 true
  attach p.1.1 p.2 (left ^^ right) left

private theorem tally_degree (names : List Nat) (test : Assignment) :
    tally names test = ((names.filter test).length % 2 == 1) := by
  induction names with
  | nil => rfl
  | cons v names ih =>
    have toggle (n : Nat) : ((n+1)%2 == 1) = !(n%2 == 1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,Bool.not_eq_true']
      rw [beq_eq_false_iff_ne]
      omega
    change test v + tally names test = (((v :: names).filter test).length % 2 == 1)
    cases value : test v <;>
      simp [value,ih,List.length_cons,toggle,Bool.add_eq_xor]

theorem balanced_iff_even_degrees (s : Switch) (names : List Nat) :
    Balanced s names ↔
      ∀ (b : Bool) (t : Tag), (names.filter (move (atPhase s b) t)).length % 2 = 0 := by
  simp only [Balanced,tally_degree,beq_eq_false_iff_ne]
  constructor <;> intro h b t <;> specialize h b t <;> omega

private theorem attach_move (s : Switch) (names : List Nat) (withGuard rhs b : Bool) (t : Tag) :
    tally (attach s.1 names withGuard rhs).vars (move (atPhase s b) t) =
      tally names (move (atPhase s b) t) := by
  cases withGuard
  · rfl
  · change move (atPhase s b) t s.1 + tally names (move (atPhase s b) t) = _
    simp [move,moving,atPhase,Bool.add_eq_xor]

private theorem attach_origin (s : Switch) (names : List Nat) (withGuard rhs b : Bool) :
    (attach s.1 names withGuard rhs).Holds (base (atPhase s b)) ↔
      ((if withGuard then b else false) ^^ phaseValue s names b) = rhs := by
  cases withGuard
  · change phaseValue s names b = rhs ↔ (false ^^ phaseValue s names b) = rhs
    simp
  · change base (atPhase s b) s.1 + phaseValue s names b = rhs ↔
      (b ^^ phaseValue s names b) = rhs
    have pin : base (atPhase s b) s.1 = b := by simp [base,atPhase]
    rw [pin,Bool.add_eq_xor]

theorem guarded_mask_law (s : Switch) (names : List Nat) (withGuard rhs : Bool) :
    check s (attach s.1 names withGuard rhs) = true ↔
      Balanced s names ∧ rhs = phaseValue s names false ∧
        withGuard = (phaseValue s names false ^^ phaseValue s names true) := by
  rw [check_exact]
  simp only [phase_law,attach_origin,attach_move]
  have orient :
      (∀ b : Bool, ((if withGuard then b else false) ^^ phaseValue s names b) = rhs) ↔
        rhs = phaseValue s names false ∧
          withGuard = (phaseValue s names false ^^ phaseValue s names true) := by
    cases z : phaseValue s names false <;> cases o : phaseValue s names true <;>
      cases withGuard <;> cases rhs <;>
      simp [Bool.forall_bool,z,o]
  exact ⟨fun h => ⟨fun b => (h b).2,orient.mp fun b => (h b).1⟩,
    fun h b => ⟨orient.mpr h.2 b,h.1 b⟩⟩

theorem liftMask_exact (s : Switch) (names : List Nat) :
    check s (liftMask (s,names)) = true ↔ Balanced s names := by
  simp [liftMask,guarded_mask_law]

theorem degree_one_blocks_law {s : Switch} {names : List Nat} {b : Bool} {t : Tag}
    (one : (names.filter (move (atPhase s b) t)).length = 1) (withGuard rhs : Bool) :
    check s (attach s.1 names withGuard rhs) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have even := (balanced_iff_even_degrees ..).mp ((guarded_mask_law ..).mp yes).1 b t
  omega

def signedCycle : Switch :=
  (0,[(1,1,false),(2,1,false),(3,2,false),(4,2,false)],
     [(1,1,true),(4,1,false),(2,2,false),(3,2,false)])

theorem signed_cycle_needs_guard :
    check signedCycle (⟨[0,1,2,3,4],false⟩ : Row) = true ∧
      check signedCycle (⟨[1,2,3,4],false⟩ : Row) = false ∧
      check signedCycle (⟨[1,2,3,4],true⟩ : Row) = false := by
  decide +kernel

def openedCycle : Switch :=
  (0,[(1,1,false),(2,1,false),(3,2,false),(4,2,false)],
     [(1,1,true),(4,3,false),(2,2,false),(3,2,false)])

theorem one_block_split_removes_cycle (withGuard rhs : Bool) :
    check openedCycle (attach 0 [1,2,3,4] withGuard rhs) = false := by
  apply degree_one_blocks_law (b := true) (t := (true,1))
  decide +kernel

open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference (Nested)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded (slice)
open CanonicalResidual.OppositeBinaryBalance.Feedback (snapshot)
open CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary (frames)
open CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary.AffineHull (common common_exact)

theorem check_compiled_common (q : Query) (s : Switch) (r : Row)
    (chartModels : ∀ (b : Bool) (a : Assignment),
      (snapshot (slice q s.1 b)).1.Holds a ↔
        ∃ bits : Tag → Bool,a = point (atPhase s b) bits) :
    check s r = true ↔ Nested [r] (common (q,s.1)) := by
  rw [check_exact,common_exact]
  have onPhase (b : Bool) :
      (∀ bits : Tag → Bool,r.Holds (point (atPhase s b) bits)) ↔
        Nested [r] (snapshot (slice q s.1 b)).1 := by
    constructor
    · intro h a valid e used
      obtain rfl := List.mem_singleton.mp used
      obtain ⟨bits,rfl⟩ := (chartModels b a).mp valid
      exact h bits
    · intro h bits
      exact h _ ((chartModels b _).mpr ⟨bits,rfl⟩) _ List.mem_cons_self
  change _ ↔ Nested [r] (snapshot (slice q s.1 false)).1 ∧
    Nested [r] (snapshot (slice q s.1 true)).1
  exact ⟨fun h => ⟨(onPhase false).mp (h false),(onPhase true).mp (h true)⟩,
    fun h b => by
      cases b
      · exact (onPhase false).mpr h.1
      · exact (onPhase true).mpr h.2⟩

end CanonicalResidual.ConditionalPartitionParity
