import ResidualAffinePhaseMaskGramAlternationImplicationNative
import ResidualAffinePhaseMaskGramHullControls
import ResidualTwoTerminalNative

/-! Learn affine restrictions in both values of a candidate guard, retain
the pins, and reassemble at most two affine cells on the original names. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)

def slice (q : Query) (v : Nat) (b : Bool) : Query :=
  ((pinState q v b).1,q.2.restrict v b)

theorem slice_exact (q : Query) (v : Nat) (b : Bool) (a : Assignment) :
    AffineUnitPropagation.Holds (slice q v b) a ↔
      AffineUnitPropagation.Holds q a ∧ a v = b := by
  change (pinState q v b).1.Holds a ∧ (q.2.restrict v b).eval a = true ↔
    (q.1.Holds a ∧ q.2.eval a = true) ∧ a v = b
  rw [pinState_holds,CNF.eval_restrict]
  have update (value : a v = b) : Function.update a v b = a := by
    funext i
    by_cases eq : i = v
    · simp [eq,value]
    · simp [Function.update_of_ne eq]
  exact ⟨fun ⟨⟨pin,board⟩,body⟩ => ⟨⟨board,by rwa [update pin] at body⟩,pin⟩,
    fun ⟨⟨board,body⟩,pin⟩ => ⟨⟨pin,board⟩,by rwa [update pin]⟩⟩

def normalizeSlice (q : Query) (v : Nat) (b : Bool) : Query :=
  RankOneClosure.close (Implication.strengthen (slice q v b))

def terminal (q : Query) : Option Equations :=
  if q.2.isEmpty || !XORSAT.solve q.1 then some q.1 else none

theorem terminal_exact {q : Query} {F : Equations} (hit : terminal q = some F)
    (a : Assignment) : F.Holds a ↔ AffineUnitPropagation.Holds q a := by
  unfold terminal at hit
  split at hit
  · rename_i done
    obtain rfl := Option.some.inj hit
    refine ⟨fun on => ⟨on,?_⟩,And.left⟩
    rcases Bool.or_eq_true_iff.mp done with cleared | dead
    · have empty : q.2 = [] := List.isEmpty_iff.mp cleared
      simp [empty,CNF.eval_nil]
    · have live := (XORSAT.solve_eq_true_iff _).mpr ⟨a,on⟩
      simp [live] at dead
  · contradiction

def phase (q : Query) (v : Nat) (b : Bool) : Option Equations :=
  terminal (normalizeSlice q v b)

theorem phase_exact {q : Query} {v : Nat} {b : Bool} {F : Equations}
    (hit : phase q v b = some F) (a : Assignment) :
    F.Holds a ↔ AffineUnitPropagation.Holds q a ∧ a v = b :=
  (terminal_exact hit a).trans ((RankOneClosure.close_exact _ a).trans
    ((Implication.strengthen_exact _ a).trans (slice_exact q v b a)))

theorem phase_of_implied {q : Query} {v : Nat} {b : Bool}
    (all : ∀ a : Assignment, (Implication.strengthen (slice q v b)).1.Holds a →
      (slice q v b).2.eval a = true) :
    ∃ F, phase q v b = some F := by
  have empty : (normalizeSlice q v b).2 = [] := Implication.close_empty_of_implied all
  exact ⟨(normalizeSlice q v b).1,by simp [phase,terminal,empty]⟩

def pair (F G : Equations) : Table := [(F,1),(G,1)]

def attempt (q : Query) (v : Nat) : Option Table :=
  (phase q v false).bind fun F => (phase q v true).map (pair F)

theorem attempt_of_phases {q : Query} {v : Nat} {F G : Equations}
    (left : phase q v false = some F) (right : phase q v true = some G) :
    attempt q v = some (pair F G) := by simp [attempt,left,right]

theorem attempt_shape {q : Query} {v : Nat} {ts : Table} (hit : attempt q v = some ts) :
    ∃ F G, phase q v false = some F ∧ phase q v true = some G ∧ ts = pair F G := by
  cases left : phase q v false with
  | none => simp [attempt,left] at hit
  | some F =>
    obtain ⟨G,right,eq⟩ := Option.map_eq_some_iff.mp (by simpa [attempt,left] using hit)
    exact ⟨F,G,rfl,right,eq.symm⟩

theorem attempt_value {q : Query} {v : Nat} {ts : Table}
    (hit : attempt q v = some ts) (a : Assignment) :
    value a ts = value a (run q.1 q.2) := by
  classical
  obtain ⟨F,G,left,right,rfl⟩ := attempt_shape hit
  have f := phase_exact left a
  have g := phase_exact right a
  change F.Holds a ↔ (q.1.Holds a ∧ q.2.eval a = true) ∧ a v = false at f
  change G.Holds a ↔ (q.1.Holds a ∧ q.2.eval a = true) ∧ a v = true at g
  rw [run_value]
  cases h : a v <;> cases e : q.2.eval a <;>
    by_cases on : q.1.Holds a <;> simp_all [pair,value,indicator]

def findGuard (q : Query) : Option Nat :=
  q.2.distinctVars.find? fun v => (attempt q v).isSome

def cover (q : Query) : Option Table := (findGuard q).bind (attempt q)

theorem cover_shape {q : Query} {ts : Table} (hit : cover q = some ts) :
    ∃ v ∈ q.2.distinctVars, attempt q v = some ts := by
  cases guard : findGuard q with
  | none => simp [cover,guard] at hit
  | some v =>
    exact ⟨v,List.mem_of_find?_eq_some guard,by simpa [cover,guard] using hit⟩

theorem cover_iff (q : Query) :
    (∃ ts, cover q = some ts) ↔
      ∃ v ∈ q.2.distinctVars, (phase q v false).isSome = true ∧ (phase q v true).isSome = true := by
  refine ⟨fun ⟨_,found⟩ => ?_,fun ⟨v,mem,left,right⟩ => ?_⟩
  · obtain ⟨v,used,hit⟩ := cover_shape found
    obtain ⟨F,G,left,right,_⟩ := attempt_shape hit
    exact ⟨v,used,by simp [left],by simp [right]⟩
  · obtain ⟨F,hF⟩ := Option.isSome_iff_exists.mp left
    obtain ⟨G,hG⟩ := Option.isSome_iff_exists.mp right
    have good : (attempt q v).isSome = true := by simp [attempt_of_phases hF hG]
    have existsGuard : (findGuard q).isSome = true := by
      unfold findGuard
      exact List.find?_isSome.mpr ⟨v,mem,good⟩
    obtain ⟨when,picked⟩ := Option.isSome_iff_exists.mp existsGuard
    have passed : (attempt q when).isSome = true :=
      List.find?_some (p := fun i : Nat => (attempt q i).isSome) picked
    obtain ⟨found,hit⟩ := Option.isSome_iff_exists.mp passed
    exact ⟨found,by simp [cover,picked,hit]⟩

def compact (ts : Table) : Table := (Support.recognize ts).getD ts

theorem compact_exact (ts : Table) (a : Assignment) : value a (compact ts) = value a ts := by
  cases h : Support.recognize ts with
  | none => simp [compact,h]
  | some out => simpa [compact,h] using Support.recognize_value h a

def infer (q : Query) : Option Table := (cover q).map compact

theorem infer_of_guard {q : Query} {v : Nat} (used : v ∈ q.2.distinctVars)
    (left : ∃ F, phase q v false = some F) (right : ∃ G, phase q v true = some G) :
    ∃ ts, infer q = some ts := by
  obtain ⟨raw,found⟩ := (cover_iff q).mpr
    ⟨v,used,Option.isSome_iff_exists.mpr left,Option.isSome_iff_exists.mpr right⟩
  exact ⟨compact raw,by simp [infer,found]⟩

theorem infer_value {q : Query} {ts : Table} (hit : infer q = some ts) (a : Assignment) :
    value a ts = value a (run q.1 q.2) := by
  obtain ⟨raw,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨v,_,h⟩ := cover_shape found
  exact (compact_exact raw a).trans (attempt_value h a)

theorem infer_size {q : Query} {ts : Table} (hit : infer q = some ts) : ts.length ≤ 2 := by
  obtain ⟨raw,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  cases h : Support.recognize raw with
  | none =>
    obtain ⟨_,_,atV⟩ := cover_shape found
    obtain ⟨F,G,_,_,rfl⟩ := attempt_shape atV
    simp only [compact,h,Option.getD_none]
    simp [pair]
  | some out =>
    rcases Support.Controls.recognize_shape h with rfl | ⟨F,w,rfl⟩ <;> simp [compact,h]

theorem infer_size_le_one_iff {q : Query} {ts : Table} (hit : infer q = some ts) :
    ts.length ≤ 1 ↔ ∃ F : Equations, ∀ a : Assignment,
      F.Holds a ↔ AffineUnitPropagation.Holds q a := by
  classical
  constructor
  · intro len
    cases ts with
    | nil =>
      refine ⟨[⟨[],true⟩],fun a => ?_⟩
      have z : value a (run q.1 q.2) = 0 := (infer_value hit a).symm.trans (by simp [value])
      change AffineSystem.Holds ([⟨[],true⟩] : Equations) a ↔ q.1.Holds a ∧ q.2.eval a = true
      rw [← run_nonzero q.1 q.2 a]
      simp [z,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]
    | cons t rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
      subst rest
      by_cases w : t.2 = 0
      · refine ⟨[⟨[],true⟩],fun a => ?_⟩
        have law := (infer_value hit a).symm
        change AffineSystem.Holds ([⟨[],true⟩] : Equations) a ↔ q.1.Holds a ∧ q.2.eval a = true
        rw [← run_nonzero q.1 q.2 a]
        simp [law,w,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]
      · refine ⟨t.1,fun a => ?_⟩
        change t.1.Holds a ↔ q.1.Holds a ∧ q.2.eval a = true
        rw [← run_nonzero q.1 q.2 a,← infer_value hit a]
        by_cases on : t.1.Holds a <;> simp [indicator,on,w]
  · rintro ⟨F,rep⟩
    obtain ⟨raw,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨_,_,build⟩ := cover_shape found
    have law (a : Assignment) : value a raw = value a [(F,1)] := by
      rw [attempt_value build a,run_value]
      have m := rep a
      change F.Holds a ↔ q.1.Holds a ∧ q.2.eval a = true at m
      by_cases on : q.1.Holds a <;> cases e : q.2.eval a <;> simp_all [indicator]
    obtain ⟨out,h⟩ := Support.recognize_complete law
    rcases Support.Controls.recognize_shape h with rfl | ⟨G,w,rfl⟩ <;> simp [compact,h]

def decide (q : Query) : Option Bool := (infer q).map fun ts => _root_.Decidable.decide (total ts ≠ 0)

theorem decide_exact {q : Query} {b : Bool} (hit : decide q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  obtain ⟨ts,found,e⟩ := Option.map_eq_some_iff.mp hit
  change Decidable.decide (total ts ≠ 0) = b at e
  rw [← e,decide_eq_true_eq]
  exact (not_congr ((Parallel.equal_total_zero (infer_value found)).trans (run_total_zero q))).trans not_not

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded
