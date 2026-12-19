import ResidualGuardedParityDelayedSyndromeCNFFrontierWidth
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open GuardedCoreProjection (interface)
open TernaryTable (Sample Table assignment)

theorem runCapped_prefix {cap : Nat} {left mid right : CNF Nat} {states out : Table}
    (ok : runCapped cap left states (mid ++ right) = some out)
    (prior : Exact left (mid ++ right) states) (nonempty : mid ≠ []) :
    ∃ cut : Table, Exact (left ++ mid) right cut ∧ (encTable cut).length ≤ cap := by
  induction mid generalizing left states with
  | nil => contradiction
  | cons row rest ih =>
    cases h : limitAdvance cap (left,row,rest ++ right,states) with
    | none => simp [runCapped,h] at ok
    | some next =>
      obtain ⟨advanced,fits⟩ := limitAdvance_some h
      have after : Exact (left ++ [row]) (rest ++ right) next := advanced ▸ advance_exact prior
      cases rest with
      | nil => exact ⟨next,by simpa using after,fits⟩
      | cons q qs =>
        have restOK : runCapped cap (left ++ [row]) next ((q :: qs) ++ right) = some out := by
          change (limitAdvance cap (left,row,(q :: qs) ++ right,states)).bind
            (fun ts => runCapped cap (left ++ [row]) ts ((q :: qs) ++ right)) = some out at ok
          rwa [h,Option.bind_some] at ok
        obtain ⟨cut,done,bounded⟩ := ih restOK after (List.cons_ne_nil _ _)
        exact ⟨cut,by simpa only [List.append_assoc,List.singleton_append] using done,bounded⟩

theorem free_interface_lower {k : Nat} {left right : CNF Nat} {states : Table}
    (exact : Exact left right states) (name : Fin k → Nat)
    (live : ∀ i, name i ∈ interface left right)
    (extensions : ∀ bits : Fin k → Bool, ∃ a : Nat → Bool, left.eval a = true ∧ ∀ i, a (name i) = bits i) :
    2^k ≤ (encTable states).length := by
  classical
  let env (bits : Fin k → Bool) := Classical.choose (extensions bits)
  let repr (bits : Fin k → Bool) : {s // s ∈ states.toFinset} :=
    ⟨project (interface left right) (env bits),
      List.mem_toFinset.mpr ((exact _).mpr ⟨env bits,(Classical.choose_spec (extensions bits)).1,rfl⟩)⟩
  have inj : Function.Injective repr := by
    intro a b eq
    funext i
    have same := congrArg (fun s : {s // s ∈ states.toFinset} => assignment s.val (name i)) eq
    change assignment (project (interface left right) (env a)) (name i) =
      assignment (project (interface left right) (env b)) (name i) at same
    rw [project_agrees (live i),project_agrees (live i)] at same
    exact ((Classical.choose_spec (extensions a)).2 i).symm.trans
      (same.trans ((Classical.choose_spec (extensions b)).2 i))
  have count := Fintype.card_le_of_injective repr inj
  have rows : 2^k ≤ states.length := by
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe] at count
    exact count.trans (List.toFinset_card_le _)
  exact rows.trans (SizedListEncoding.length_le (encA := encNames) (encL := encTable) states)

theorem full_interface_lower {n : Nat} {left right : CNF Nat} {states : Table}
    (exact : Exact left right states) (universal : ∀ a, left.eval a = true)
    (live : ∀ i : Fin n, i.val ∈ interface left right) :
    2^n ≤ (encTable states).length := by
  apply free_interface_lower exact Fin.val live
  intro bits
  let a (v : Nat) := if h : v < n then bits ⟨v,h⟩ else false
  exact ⟨a,universal a,fun i => by simp only [a,dite_eq_left i.isLt]⟩

theorem decideWithPolyBudget_free_declines {d k : Nat} {left right : CNF Nat}
    (nonempty : left ≠ []) (name : Fin k → Nat)
    (live : ∀ i, name i ∈ interface left right)
    (extensions : ∀ bits : Fin k → Bool, ∃ a : Nat → Bool, left.eval a = true ∧ ∀ i, a (name i) = bits i)
    (tooLarge : polyBudget d (left ++ right) < 2^k) :
    decideWithPolyBudget d (left ++ right) = none := by
  unfold decideWithPolyBudget decideCapped
  cases h : runCapped (polyBudget d (left ++ right)) [] [[]] (left ++ right) with
  | none => rfl
  | some out =>
    have init : Exact [] (left ++ right) [[]] := by
      intro s
      simp [interface,project,CNF.vars]
    obtain ⟨cut,exact,bound⟩ := runCapped_prefix h init nonempty
    have lower := free_interface_lower (by simpa using exact : Exact left right cut) name live extensions
    exact (Nat.not_lt_of_le (lower.trans bound) tooLarge).elim

theorem decideWithPolyBudget_prefix_declines {d n : Nat} {left right : CNF Nat}
    (nonempty : left ≠ []) (universal : ∀ a, left.eval a = true)
    (live : ∀ i : Fin n, i.val ∈ interface left right)
    (tooLarge : polyBudget d (left ++ right) < 2^n) :
    decideWithPolyBudget d (left ++ right) = none := by
  refine decideWithPolyBudget_free_declines nonempty Fin.val live ?_ tooLarge
  intro bits
  let a (v : Nat) := if h : v < n then bits ⟨v,h⟩ else false
  exact ⟨a,universal a,fun i => by simp only [a,dite_eq_left i.isLt]⟩

#print axioms free_interface_lower
#print axioms decideWithPolyBudget_free_declines
#print axioms runCapped_prefix
#print axioms full_interface_lower
#print axioms decideWithPolyBudget_prefix_declines

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier
