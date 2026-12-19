import ResidualAffineCoverGuardResynthesize

/-! A trace records the live rank-one exclusions in reverse chronological
order. Inactive denials do not change the affine board. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineRelativeBasis (holds_append select_length)
open DistinctSupports (support)
open Linear (Nonzero Pins make_pins)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (make relative)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def footprint (trace : CNF Nat) : Finset Nat :=
  trace.foldr (fun c s => support c ∪ s) ∅

def Avoids (trace : CNF Nat) (a : Assignment) : Prop :=
  ∀ c ∈ trace,¬ (make c).Holds a

inductive Trail (f : CNF Nat) (h : Equations) : CNF Nat → Equations → Prop
  | start : Trail f h [] h
  | extend {trace : CNF Nat} {b : Equations} {c : Clause Nat} {e : Eqn} :
      Trail f h trace b → c ∈ f → c ∉ trace →
      XORSAT.Satisfiable (make c ++ b) → rank b (make c) = 1 →
      AffineRelativeBasis.Presents b (make c) [e] →
      Trail f h (c :: trace) (b ++ [AffineWidthTwo.negate e])

theorem trail_clauses {f trace : CNF Nat} {h b : Equations} (walk : Trail f h trace b) :
    trace.Nodup ∧ trace ⊆ f := by
  induction walk with
  | start => simp
  | extend previous listed fresh live one presentation ih =>
    exact ⟨List.nodup_cons.mpr ⟨fresh,ih.1⟩,fun _ hx =>
      (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ listed) (fun old => ih.2 old)⟩

theorem trail_exact {f trace : CNF Nat} {h b : Equations} (walk : Trail f h trace b)
    (a : Assignment) : b.Holds a ↔ h.Holds a ∧ Avoids trace a := by
  induction walk with
  | start => simp [Avoids]
  | @extend trace b c e previous listed fresh live one presentation ih =>
    have single : AffineSystem.Holds [AffineWidthTwo.negate e] a ↔ ¬ e.Holds a := by
      simp [AffineSystem.Holds,AffineWidthTwo.negate_exact]
    have cut (on : b.Holds a) : e.Holds a ↔ (make c).Holds a := by
      simpa [AffineSystem.Holds] using presentation a on
    constructor
    · intro on
      obtain ⟨before,off⟩ := (holds_append ..).mp on
      obtain ⟨inside,old⟩ := ih.mp before
      have avoids : ¬ (make c).Holds a := fun hit => (single.mp off) ((cut before).mpr hit)
      exact ⟨inside,fun d used => (List.mem_cons.mp used).elim
        (fun eq => eq.symm ▸ avoids) (fun dOld => old d dOld)⟩
    · rintro ⟨on,avoids⟩
      have before : b.Holds a := ih.mpr ⟨on,fun d used => avoids d (by simp [used])⟩
      exact (holds_append ..).mpr ⟨before,single.mpr (fun hits => avoids c (by simp) ((cut before).mp hits))⟩

theorem trail_live {f trace : CNF Nat} {h b : Equations} (initial : XORSAT.Satisfiable h)
    (walk : Trail f h trace b) : XORSAT.Satisfiable b := by
  cases walk with
  | start => exact initial
  | extend previous listed fresh live one presentation => exact exit_live live one presentation

theorem trail_rank {f trace : CNF Nat} {h b : Equations} (walk : Trail f h trace b) :
    rank [] b ≤ rank [] h + trace.length := by
  induction walk with
  | start => simp
  | @extend trace b c e previous listed fresh live one presentation ih =>
    have addOne : rank b [AffineWidthTwo.negate e] ≤ 1 := select_length _ _
    rw [absolute_append,List.length_cons]
    omega

theorem footprint_nonzero {f trace : CNF Nat} (nz : Nonzero f) (included : trace ⊆ f) :
    0 ∉ footprint trace := by
  induction trace with
  | nil => simp [footprint]
  | cons c trace ih =>
    change 0 ∉ support c ∪ footprint trace
    intro hit
    rcases Finset.mem_union.mp hit with first | rest
    · exact nz c (included (by simp)) first
    · exact ih (fun r seen => included (by simp [seen])) rest

theorem trail_pins {f trace : CNF Nat} {h b : Equations}
    (shape : f.IsExactThreeDistinct) (walk : Trail f h trace b)
    {a t : Assignment} (onA : b.Holds a) (onT : b.Holds t) :
    Pins (footprint trace) (relative a) t := by
  induction walk with
  | start => simp [footprint,Pins]
  | @extend trace b c e previous listed fresh live one presentation ih =>
    intro v observed
    obtain ⟨m,model⟩ := live
    obtain ⟨mBad,mIn⟩ := (holds_append ..).mp model
    rcases Finset.mem_union.mp observed with newest | old
    · exact pinned_after_exit (shape c listed) presentation mIn mBad onA onT v newest
    · exact ih ((holds_append ..).mp onA).1 ((holds_append ..).mp onT).1 v old

theorem footprint_rank {s : Finset Nat} {b : Equations} (nz : 0 ∉ s)
    (live : XORSAT.Satisfiable b)
    (fixed : ∀ a t : Assignment,b.Holds a → b.Holds t → Pins s (relative a) t) :
    s.card ≤ rank [] b := by
  obtain ⟨a,on⟩ := live
  have included : Entails b (pinRows s a) := fun t inside =>
    (pinRows_exact ..).mpr (fixed a t on inside)
  have bound := (rank_entailment ⟨a,on⟩ included).1
  rwa [pinRows_rank s a nz] at bound

theorem trail_suffix_bound {f trace : CNF Nat} {h b : Equations}
    (shape : f.IsExactThreeDistinct) (nz : Nonzero f) (live : XORSAT.Satisfiable h)
    (walk : Trail f h trace b) {past : CNF Nat} (suffix : past <:+ trace) :
    (footprint past).card ≤ rank [] h + past.length := by
  induction walk with
  | start =>
    obtain rfl := List.eq_nil_of_suffix_nil suffix
    simp [footprint]
  | @extend trace b c e previous listed fresh active one presentation ih =>
    rcases List.suffix_cons_iff.mp suffix with rfl | older
    · have walked : Trail f h (c :: trace) (b ++ [AffineWidthTwo.negate e]) :=
        .extend previous listed fresh active one presentation
      have withoutZero := footprint_nonzero nz (trail_clauses walked).2
      have same := footprint_rank withoutZero (trail_live live walked)
        (fun a t => trail_pins shape walked (a := a) (t := t))
      exact same.trans (trail_rank walked)
    · exact ih older

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
