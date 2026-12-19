import ResidualAffineCoverClosureNative
import ResidualAffinePhaseMaskGramAlternationBound

/-! Join the affine envelopes of the two rank-one closures. The join
can prove new equations even when neither arm decides satisfiability. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverBranchHull

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open AffineCoverClosure (close)
open AffineClauseLearning (pin)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
  (Table value indicator)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
  (hull_shape)

set_option maxRecDepth 15000
set_option maxHeartbeats 3900000

def arm (q : Query) (v : Nat) (b : Bool) : Query :=
  close (pin (v,b) :: q.1,q.2)

def table (q : Query) (v : Nat) : Table :=
  [((arm q v false).1,1),((arm q v true).1,1)]

def report (q : Query) (v : Nat) : Equations :=
  (Support.hull (table q v)).getD AffineCoverLeaf.bottom

def EitherBoard (q : Query) (v : Nat) (a : Assignment) : Prop :=
  (arm q v false).1.Holds a ∨ (arm q v true).1.Holds a

theorem table_support (q : Query) (v : Nat) (a : Assignment) :
    value a (table q v) ≠ 0 ↔ EitherBoard q v a := by
  classical
  by_cases lo : (arm q v false).1.Holds a <;> by_cases hi : (arm q v true).1.Holds a <;>
    simp [table,value,indicator,EitherBoard,lo,hi]

theorem arm_exact (q : Query) (v : Nat) (b : Bool) (a : Assignment) :
    AffineCoverClosure.Holds (arm q v b) a ↔ a v = b ∧ AffineCoverClosure.Holds q a := by
  rw [arm,AffineCoverClosure.close_exact]
  simp only [AffineCoverClosure.Holds,AffineSystem.Holds,List.forall_mem_cons,AffineClauseVolume.pin_holds]
  tauto

theorem report_contains {q : Query} {v : Nat} {a : Assignment}
    (on : EitherBoard q v a) : (report q v).Holds a := by
  cases hit : Support.hull (table q v) with
  | none => exact (((table_support q v a).mpr on) ((Support.hull_none _).mp hit a)).elim
  | some h =>
    simpa only [report,hit,Option.getD_some] using (Support.hull_exact hit).1 a
      ((table_support q v a).mpr on)

theorem report_least (q : Query) (v : Nat) (F : Equations)
    (safe : ∀ a, EitherBoard q v a → F.Holds a) :
    ∀ a, (report q v).Holds a → F.Holds a := by
  cases hit : Support.hull (table q v) with
  | none =>
    intro a on
    have bad : AffineCoverLeaf.bottom.Holds a := by simpa only [report,hit,Option.getD_none] using on
    have never : ¬ AffineCoverLeaf.bottom.Holds a := by
      simp [AffineCoverLeaf.bottom,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]
    exact (never bad).elim
  | some h =>
    intro a on
    have inside : h.Holds a := by simpa only [report,hit,Option.getD_some] using on
    exact (Support.hull_exact hit).2.1 F (fun w live => safe w ((table_support q v w).mp live)) a inside

theorem report_sound {q : Query} {v : Nat} {a : Assignment} (on : AffineCoverClosure.Holds q a) :
    (report q v).Holds a := by
  apply report_contains
  cases choice : a v with
  | false => exact .inl ((arm_exact q v false a).mpr ⟨choice,on⟩).1
  | true => exact .inr ((arm_exact q v true a).mpr ⟨choice,on⟩).1

theorem report_exact_law (q : Query) (v : Nat) (F : Equations) :
    (∀ a, (report q v).Holds a → F.Holds a) ↔
      (∀ a, (arm q v false).1.Holds a → F.Holds a) ∧
      (∀ a, (arm q v true).1.Holds a → F.Holds a) := by
  constructor
  · intro known
    exact ⟨fun a h => known a (report_contains (.inl h)),fun a h => known a (report_contains (.inr h))⟩
  · rintro ⟨left,right⟩
    exact report_least _ _ _ (fun a h => h.elim (left a) (right a))

private theorem closed_scope {q : Query} {ns : List Nat}
    (base : ∀ e ∈ q.1, e.vars ⊆ ns) (pending : ∀ e ∈ q.2.flatten, e.vars ⊆ ns) :
    ∀ e ∈ (close q).1, e.vars ⊆ ns := by
  intro e used
  have limit := (AffineCoverClosure.round_invariants q q.2.length).2.2.2 used
  rcases List.mem_append.mp limit with old | extra
  · exact base e old
  · rcases List.mem_append.mp extra with zero | neg
    · have eq : e = ⟨[],true⟩ := List.mem_singleton.mp zero
      simp [eq]
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp neg
      exact pending r hr

private theorem arm_scope {q : Query} {ns : List Nat} {v : Nat} (on : v ∈ ns)
    (base : ∀ e ∈ q.1, e.vars ⊆ ns) (pending : ∀ e ∈ q.2.flatten, e.vars ⊆ ns) (b : Bool) :
    ∀ e ∈ (arm q v b).1, e.vars ⊆ ns := by
  apply closed_scope (q := (pin (v,b) :: q.1,q.2)) _ pending
  intro e used
  rcases List.mem_cons.mp used with rfl | prior
  · simpa [pin] using on
  · exact base e prior

theorem report_scope {q : Query} {ns : List Nat} {v : Nat} (on : v ∈ ns)
    (base : ∀ e ∈ q.1, e.vars ⊆ ns) (pending : ∀ e ∈ q.2.flatten, e.vars ⊆ ns) :
    ∀ e ∈ report q v, e.vars.Nodup ∧ e.vars ⊆ ns := by
  have names : Support.names (table q v) ⊆ ns := by
    intro w used
    obtain ⟨e,entries,inside⟩ := XORSAT.mem_labels.mp used
    obtain ⟨entry,h,he⟩ := List.mem_flatMap.mp entries
    rcases List.mem_cons.mp h with rfl | last
    · exact arm_scope on base pending false e he inside
    · obtain rfl := List.mem_singleton.mp last
      exact arm_scope on base pending true e he inside
  cases hit : Support.hull (table q v) with
  | none =>
    intro e used
    have row : e = ⟨[],true⟩ := List.mem_singleton.mp (by simpa only [report,hit,Option.getD_none,AffineCoverLeaf.bottom] using used)
    simp [row]
  | some H =>
    intro e used
    have inHull : e ∈ H := by simpa only [report,hit,Option.getD_some] using used
    have one := (hull_shape hit).1 e inHull
    exact ⟨one.nodup (XORSAT.nodup_labels _),fun w hw => names (one.subset hw)⟩

#print axioms arm_exact
#print axioms report_contains
#print axioms report_least
#print axioms report_sound
#print axioms report_exact_law
#print axioms report_scope

end CanonicalResidual.PhaseJoin.AffineCoverBranchHull
