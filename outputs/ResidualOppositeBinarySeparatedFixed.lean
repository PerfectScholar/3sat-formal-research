import ResidualOppositeBinarySeparatedLift

/-! Run only the exterior feedback. One last gate at the exterior fixed point
makes both lifted lists fixed in the original phase computations. -/
namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open Feedback (Pending catalogue queryWith)

set_option maxRecDepth 8500
set_option maxHeartbeats 2500000

def advanceExterior (q : Query) (state : Option Pending) : Option Pending :=
  match state with
  | none => none
  | some pool =>
      let frame := queryWith (q,pool)
      if exteriorOpen frame then some (outerRetain frame pool) else none

theorem advanceExterior_some (q : Query) (pool : Pending) :
    advanceExterior q (some pool) =
      if exteriorOpen (queryWith (q,pool)) then some (Feedback.step q pool) else none := rfl

private theorem advance_witness {q : Query} {s : Option Pending} {pool : Pending}
    (hit : advanceExterior q s = some pool) :
    ∃ p, s = some p ∧ exteriorOpen (queryWith (q,p)) = true ∧ Feedback.step q p = pool := by
  cases s with
  | none => simp [advanceExterior] at hit
  | some p =>
      rw [advanceExterior_some] at hit
      split at hit
      · exact ⟨p,rfl,by assumption,Option.some.inj hit⟩
      · contradiction

theorem exterior_iterate_exact {q : Query} (i : Nat) {p : Pending}
    (hit : (advanceExterior q)^[i] (some (catalogue q.2)) = some p) :
    (Feedback.step q)^[i] (catalogue q.2) = p := by
  induction i generalizing p with
  | zero => exact Option.some.inj hit
  | succ i ih =>
      rw [Function.iterate_succ_apply'] at hit ⊢
      obtain ⟨prev,before,_,done⟩ := advance_witness hit
      rw [ih before,done]

private theorem held_through_iterate (q : Query) (i : Nat) (a : Assignment) :
    AffineUnitPropagation.Holds (queryWith (q,(Feedback.step q)^[i] (catalogue q.2))) a ↔
      AffineUnitPropagation.Holds q a := by
  induction i with
  | zero =>
      change AffineUnitPropagation.Holds (queryWith (q,catalogue q.2)) a ↔ _
      rw [Feedback.initial_exact]
  | succ i ih => rw [Function.iterate_succ_apply',Feedback.step_exact,ih]

theorem exterior_iterate_rejects {q : Query} (i : Nat)
    (halt : (advanceExterior q)^[i] (some (catalogue q.2)) = none) :
    ¬ ∃ a : Assignment, AffineUnitPropagation.Holds q a := by
  induction i with
  | zero => contradiction
  | succ i ih =>
      rw [Function.iterate_succ_apply'] at halt
      cases before : (advanceExterior q)^[i] (some (catalogue q.2)) with
      | none => exact ih before
      | some prev =>
          rw [before,advanceExterior_some] at halt
          have closed : exteriorOpen (queryWith (q,prev)) = false := by
            by_contra missing
            have gate : exteriorOpen (queryWith (q,prev)) = true := by
              cases checked : exteriorOpen (queryWith (q,prev)) <;> simp_all
            simp [gate] at halt
          rintro ⟨a,model⟩
          have was := (held_through_iterate q i a).mpr model
          rw [exterior_iterate_exact i before] at was
          exact exteriorOpen_refutes closed ⟨a,was⟩

theorem branch_follows_exterior {q : Query} (scope : located (other low) q) (b : Bool)
    (i : Nat) {p : Pending} (hit : (advanceExterior q)^[i+1] (some (catalogue q.2)) = some p) :
    (Feedback.step (phaseBase b q))^[i+1] (catalogue (phaseBase b q).2) = liftPending b q p := by
  induction i generalizing p with
  | zero =>
      rw [Function.iterate_succ_apply'] at hit ⊢
      obtain ⟨before,same,gate,done⟩ := advance_witness hit
      have base : catalogue q.2 = before := Option.some.inj same
      subst before
      have first : exteriorOpen q = true := by simpa only [Feedback.initial_exact] using gate
      change Feedback.step (phaseBase b q) (catalogue (phaseBase b q).2) = liftPending b q p
      rw [lift_first_exact scope b first,done]
  | succ i ih =>
      rw [Function.iterate_succ_apply'] at hit ⊢
      obtain ⟨before,prior,gate,done⟩ := advance_witness hit
      rw [ih prior,lift_step_exact scope b before gate,done]

def completeExterior (q : Query) : Option Pending :=
  (advanceExterior q)^[(catalogue q.2).length + 1] (some (catalogue q.2))

theorem completed_exterior_rejects {q : Query} (halt : completeExterior q = none) :
    ¬ ∃ a : Assignment, AffineUnitPropagation.Holds q a :=
  exterior_iterate_rejects _ halt

theorem completed_exterior_fixed {q : Query} {p : Pending} (hit : completeExterior q = some p) :
    p = Feedback.close q ∧ exteriorOpen (queryWith (q,p)) = true := by
  change (advanceExterior q)^[(catalogue q.2).length + 1] (some (catalogue q.2)) = some p at hit
  rw [Function.iterate_succ_apply'] at hit
  obtain ⟨before,prior,gate,done⟩ := advance_witness hit
  have exactClose : Feedback.close q = before := exterior_iterate_exact _ prior
  have atFixed := Feedback.close_fixed q
  rw [exactClose,done] at atFixed
  exact ⟨atFixed.trans exactClose.symm,atFixed ▸ gate⟩

private theorem fixed_iterates_same {α : Type*} (f : α → α) (a : α) (i j : Nat)
    (left : f (f^[i] a) = f^[i] a) (right : f (f^[j] a) = f^[j] a) :
    f^[i] a = f^[j] a := by
  have start : f^[j+i] a = f^[i] a := by
    rw [Function.iterate_add_apply,Function.iterate_fixed left]
  have finish : f^[j+i] a = f^[j] a := by
    rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_fixed right]
  exact start.symm.trans finish

theorem completeExterior_lifts_fixed {q : Query} (scope : located (other low) q)
    {p : Pending} (hit : completeExterior q = some p) (b : Bool) :
    liftPending b q p = Feedback.fastClose (phaseBase b q) := by
  have ⟨outer,gate⟩ := completed_exterior_fixed hit
  have before : Feedback.step q p = p := by rw [outer,Feedback.close_fixed]
  have synced := branch_follows_exterior scope b (catalogue q.2).length hit
  have localFixed : Feedback.step (phaseBase b q) (liftPending b q p) = liftPending b q p := by
    rw [lift_step_exact scope b p gate,before]
  rw [Feedback.fastClose_exact,← synced]
  apply fixed_iterates_same
  · rw [synced,localFixed]
  · exact Feedback.close_fixed _

end CanonicalResidual.OppositeBinaryBalance.Separated
