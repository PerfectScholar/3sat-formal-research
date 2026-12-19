import ResidualAffinePhaseMaskGramAlternationGuardedNative

/-! Join unfinished affine phase boards before resuming the clause stream.
The hull retains exactly the affine consequences shared by those boards. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Envelope

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 850000

def impossible : Equations := [⟨[],true⟩]

theorem impossible_never (a : Assignment) : ¬ impossible.Holds a := by
  simp [impossible,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]

def join (ts : Table) : Equations := (Support.hull ts).getD impossible

theorem join_contains (ts : Table) (a : Assignment) (on : value a ts ≠ 0) :
    (join ts).Holds a := by
  cases h : Support.hull ts with
  | none => exact (on ((Support.hull_none ts).mp h a)).elim
  | some F => exact (by simpa [join,h] using (Support.hull_exact h).1 a on)

theorem join_least {ts : Table} {F : Equations} (contains : Support.Closed (ts,F)) :
    Nested F (join ts) := by
  intro a on
  cases h : Support.hull ts with
  | none => exact (impossible_never a (by simpa [join,h] using on)).elim
  | some G => exact (Support.hull_exact h).2.1 F contains a (by simpa [join,h] using on)

theorem pair_support (F G : Equations) (a : Assignment) :
    value a (pair F G) ≠ 0 ↔ F.Holds a ∨ G.Holds a := by
  classical
  by_cases left : F.Holds a <;> by_cases right : G.Holds a <;>
    simp [pair,value,indicator,left,right]

def atGuard (q : Query) (v : Nat) : Equations :=
  join (pair (normalizeSlice q v false).1 (normalizeSlice q v true).1)

theorem normalizeSlice_exact (q : Query) (v : Nat) (b : Bool) (a : Assignment) :
    AffineUnitPropagation.Holds (normalizeSlice q v b) a ↔
      AffineUnitPropagation.Holds q a ∧ a v = b :=
  (RankOneClosure.close_exact _ a).trans ((Implication.strengthen_exact _ a).trans (slice_exact q v b a))

theorem atGuard_model {q : Query} (v : Nat) {a : Assignment} (model : AffineUnitPropagation.Holds q a) :
    (atGuard q v).Holds a := by
  apply join_contains
  apply (pair_support ..).mpr
  cases h : a v with
  | false => exact Or.inl ((normalizeSlice_exact q v false a).mpr ⟨model,h⟩).1
  | true => exact Or.inr ((normalizeSlice_exact q v true a).mpr ⟨model,h⟩).1

theorem atGuard_inherits_frame (q : Query) (v : Nat) :
    Nested q.1 (atGuard q v) := by
  apply join_least
  intro a nz
  have branch (b : Bool) (on : (normalizeSlice q v b).1.Holds a) : q.1.Holds a := by
    have strengthened := RankOneClosure.iterate_board (Implication.strengthen (slice q v b)) _ a on
    have sliced := ((holds_append ..).mp strengthened).2
    exact ((pinState_holds q v b a).mp sliced).2
  exact ((pair_support ..).mp nz).elim (branch false) (branch true)

theorem atGuard_strongest (q : Query) (v : Nat) (F : Equations) :
    Nested F (atGuard q v) ↔
      Nested F (normalizeSlice q v false).1 ∧ Nested F (normalizeSlice q v true).1 := by
  refine ⟨fun entail => ⟨?_,?_⟩,fun ⟨left,right⟩ => ?_⟩
  · exact fun a on => entail a (join_contains _ a ((pair_support ..).mpr (Or.inl on)))
  · exact fun a on => entail a (join_contains _ a ((pair_support ..).mpr (Or.inr on)))
  · exact join_least fun a nz => ((pair_support ..).mp nz).elim (left a) (right a)

def compressFrame (F : Equations) : Equations := join (start F)

theorem compressFrame_exact (F : Equations) (a : Assignment) :
    (compressFrame F).Holds a ↔ F.Holds a := by
  classical
  constructor
  · apply join_least (ts := start F)
    intro x nz
    by_contra notOn
    exact nz (by simp [start,indicator,notOn])
  · intro on
    exact join_contains _ _ (by simp [start,indicator,on])

def harvest (q : Query) : Equations := q.2.distinctVars.flatMap (atGuard q)

def nextFrame (q : Query) : Equations := compressFrame (harvest q ++ q.1)

theorem nextFrame_model {q : Query} {a : Assignment}
    (on : AffineUnitPropagation.Holds q a) : (nextFrame q).Holds a := by
  apply (compressFrame_exact ..).mpr
  refine (holds_append ..).mpr ⟨?_,on.1⟩
  intro e used
  obtain ⟨v,_,he⟩ := List.mem_flatMap.mp used
  exact atGuard_model v on e he

theorem nextFrame_inherits (q : Query) : Nested q.1 (nextFrame q) :=
  fun _ on => ((holds_append ..).mp ((compressFrame_exact ..).mp on)).2

def sweep (q : Query) : Query :=
  let F := nextFrame q
  if same F q.1 then q else (F,q.2)

theorem sweep_body (q : Query) : (sweep q).2 = q.2 := by
  by_cases h : same (nextFrame q) q.1 = true <;> simp [sweep,h]

theorem sweep_inherits (q : Query) : Nested q.1 (sweep q).1 := by
  by_cases h : same (nextFrame q) q.1 = true
  · simpa only [sweep,h,ite_true] using (show Nested q.1 q.1 from fun _ fit => fit)
  · rw [show sweep q = (nextFrame q,q.2) by simp [sweep,h]]
    exact nextFrame_inherits q

theorem sweep_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (sweep q) a ↔ AffineUnitPropagation.Holds q a := by
  by_cases h : same (nextFrame q) q.1 = true
  · simp [sweep,h]
  · rw [show sweep q = (nextFrame q,q.2) by simp [sweep,h]]
    change ((nextFrame q).Holds a ∧ q.2.eval a = true) ↔ q.1.Holds a ∧ q.2.eval a = true
    exact ⟨fun fit => ⟨nextFrame_inherits q a fit.1,fit.2⟩,
      fun fit => ⟨nextFrame_model (q := q) fit,fit.2⟩⟩

theorem sweep_eq_or_strict (q : Query) :
    sweep q = q ∨ (sweep q).2 = q.2 ∧ same (sweep q).1 q.1 ≠ true := by
  by_cases h : same (nextFrame q) q.1 = true
  · exact Or.inl (by simp [sweep,h])
  · exact Or.inr (by simp [sweep,h])

theorem sweep_fixed_iff (q : Query) :
    sweep q = q ↔ ∀ v ∈ q.2.distinctVars, Nested (atGuard q v) q.1 := by
  have sem : same (nextFrame q) q.1 = true ↔
      ∀ v ∈ q.2.distinctVars, Nested (atGuard q v) q.1 := by
    rw [same_exact]
    refine ⟨fun sameBoard v used a on e mem => ?_,fun all a => ⟨nextFrame_inherits q a,?_⟩⟩
    · have near := ((holds_append ..).mp ((compressFrame_exact ..).mp ((sameBoard a).mpr on))).1
      exact near e (List.mem_flatMap.mpr ⟨v,used,mem⟩)
    · intro on
      apply (compressFrame_exact ..).mpr
      refine (holds_append ..).mpr ⟨?_,on⟩
      intro e used
      obtain ⟨v,mem,belongs⟩ := List.mem_flatMap.mp used
      exact all v mem a on e belongs
  rw [← sem]
  by_cases h : same (nextFrame q) q.1 = true
  · simp [sweep,h]
  · have distinct : (nextFrame q,q.2) ≠ q := fun eq => by
      have frame : nextFrame q = q.1 := congrArg Prod.fst eq
      apply h
      simp [frame]
    simp [sweep,h,distinct]

theorem sweep_prefixes {q : Query} (ready : PrefixRepresentable q) :
    PrefixRepresentable (sweep q) :=
  Closure.filtered_inherits (keep := fun _ => true) (by simp [sweep_body,List.filter_true])
    (sweep_inherits q) (fun _ _ _ _ h => by simp at h) ready

theorem iterate_exact (q : Query) (n : Nat) (a : Assignment) :
    AffineUnitPropagation.Holds (sweep^[n] q) a ↔ AffineUnitPropagation.Holds q a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',sweep_exact,ih]

theorem iterate_prefixes {q : Query} (ready : PrefixRepresentable q) (n : Nat) :
    PrefixRepresentable (sweep^[n] q) := by
  induction n with
  | zero => exact ready
  | succ n ih => rw [Function.iterate_succ_apply']; exact sweep_prefixes ih

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Envelope
