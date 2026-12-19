import ResidualAffineObservationRankSharedStackNative

/-! A single native loop with a polynomial bound for every intermediate tape. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Stack

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineClauseVolume (Query)

set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
attribute [local irreducible] ComputableInPolyTime

private abbrev Q := encQuery
private abbrev U := encUnary
private abbrev T := encTask
private abbrev V := encVerdict
private abbrev S := encState
private abbrev R := encList V

theorem control_budget_poly (k : Nat) :
    ComputableInPolyTime (fun q : Query => controlBudget k (Q q).length) Q U := by
  let bits := encoding_length Q
  let branches := unary_mul' (const (encOut := U) (2^k)) (unary_add' bits (const 1))
  let power := (unary_pow (k+1)).comp bits
  let calls := unary_add' (unary_mul' (unary_add' branches (const 1)) power) (const 1)
  exact unary_mul' (const (encOut := U) 2) calls

theorem tape_budget_poly (k : Nat) :
    PolyBounded (fun q : Query => (Q q).length) (fun q => tapeBudget k (Q q).length) := by
  let size : Query → Nat := fun q => (Q q).length
  have n : PolyBounded size size := PolyBounded.self
  have times := (control_budget_poly k).polyBounded
  have plus := n.add (.const 1)
  have query := (((PolyBounded.const 2).mul (plus.mul (((PolyBounded.const 12).mul n).add
    (.const 9)))).add (.const 1)).add n
  have perPhase := plus.mul (((PolyBounded.const 2).mul query).add (.const 1))
  have menus := (((PolyBounded.const (2^k)).mul (((PolyBounded.const 2).mul perPhase).add
    (.const 1)))).add (.const 1)
  have task := ((((PolyBounded.const 2).mul n).add query).add (.const 2)).add menus
  have fan := (PolyBounded.const (2^k)).mul plus
  have pending := (PolyBounded.const 1).add (times.mul (fan.add (.const 1)))
  have frames := pending.mul (((PolyBounded.const 2).mul task).add (.const 1))
  exact (((PolyBounded.const 2).mul frames).add (.const 1)).add ((PolyBounded.const 7).mul times)

theorem initial_poly : ComputableInPolyTime initial Q S := by
  let task := (sumInl (encPair U Q) encMenus).comp (observationRank_poly.prod id')
  have jobs := cons' task (const (encOut := encList T) [])
  exact jobs.prod (const (encOut := R) [])

theorem run_iterate (k cap n : Nat) (s : State) : run k cap n s = (tick k cap)^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simpa only [run,Function.iterate_succ_apply] using ih (tick k cap s)

attribute [local irreducible] tick initial controlBudget in
theorem execute_native (k cap : Nat) : ComputableInPolyTime (execute k cap) Q V := by
  have machine := (iterateWith_spec (step := fun (_ : Query) s => tick k cap s)
    (id' (encIn := Q)) (control_budget_poly k) initial_poly ((tick_poly k cap).comp (snd Q S))
    (SafeState k) (initial_safe k) (fun _ _ _ _ s => safe_tick (cap := cap) s)
    (tape_budget_poly k) (fun _ _ _ time safe => safe_state_encoding safe time)).1
  let read := (headD (encA := V) (encL := R) none).comp (snd (encList T) R)
  exact (read.comp machine).of_enc_eq (fun q => by
    unfold execute
    simp only [run_iterate,Function.comp_apply,initial,controlBudget])

theorem solve_native (k cap : Nat) : ComputableInPolyTime (Shared.solve k cap) Q V :=
  (execute_native k cap).of_enc_eq (fun q => congrArg V (execute_eq k cap q).symm)

theorem execute_exact {k cap : Nat} {q : Query} {b : Bool} (hit : execute k cap q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  rw [execute_eq] at hit
  exact Shared.solve_exact hit

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Stack