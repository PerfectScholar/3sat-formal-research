import ResidualAffineBoundarySyndromeGuardPathPropagationNative
import ResidualAffineBoundarySyndromeGuardPathFactorsControls
import ResidualAffineBoundarySyndromeGuardPathFactorsRawLadder

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.Propagation.Bypass

open Cslib.Logic.PL
open AffineRows (Equations)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire ReachEnd active active_mem Arc Graph bySet clash clash_exact guards on)
open Factors.Controls (bypass)

set_option maxHeartbeats 650000
set_option maxRecDepth 3500

attribute [local irreducible] clash Factors.factor

def Fresh (tag : Literal Nat) (ws : List Wire) : Prop :=
  ∀ w ∈ ws, ∀ l, w.1 = some l → l.1 ≠ tag.1

private theorem condition_no_pins (ws : List Wire) : condition ws [] = ws := by
  unfold condition
  induction ws with
  | nil => rfl
  | cons w tail ih =>
    have eq : update [] w = some w := by
      rcases w with ⟨_ | _,_⟩ <;> rfl
    simp only [List.filterMap_cons,eq,ih]

private theorem condition_fresh_tail {ws : List Wire} {tag : Literal Nat} (fresh : Fresh tag ws) :
    condition ws [tag] = ws := by
  unfold condition
  calc
    ws.filterMap (update [tag]) = ws.filterMap some := by
      apply List.filterMap_congr
      intro w hw
      cases h : w.1 with
      | none => simp [update,h]
      | some l =>
        have away := fresh w hw l h
        have distinct : l ≠ tag := fun e => away (congrArg Prod.fst e)
        have different : flip l ≠ tag := by
          intro e
          have equalName : (flip l).1 = tag.1 := congrArg (fun k : Literal Nat => k.1) e
          exact away equalName
        simp [update,h,distinct,different]
    _ = ws := List.filterMap_some

theorem condition_bypass {tag : Literal Nat} {ws : List Wire} (fresh : Fresh tag ws) :
    condition (bypass tag ws) [tag] = ws := by
  have head : update [tag] (some tag,(0,1)) = none := by simp [update]
  change ((some tag,(0,1)) :: ws).filterMap (update [tag]) = ws
  simpa only [List.filterMap_cons,head,condition] using condition_fresh_tail fresh

theorem bypass_reaches (tag : Literal Nat) (ws : List Wire) (flag : Literal Nat → Bool) :
    ReachEnd (active (bypass tag ws) flag) ↔ flag tag = true ∨ ReachEnd (active ws flag) := by
  cases h : flag tag with
  | false =>
    simp only [active,bypass,List.filter_cons,on,Option.elim_some,h,Bool.false_eq_true,ite_false,false_or]
  | true =>
    have direct : Arc (active (bypass tag ws) flag) 0 1 :=
      active_mem.mpr ⟨(some tag,(0,1)),List.mem_cons_self,h,rfl⟩
    exact ⟨fun _ => Or.inl rfl,fun _ => .single direct⟩

private theorem guard_listed (tag : Literal Nat) (ws : List Wire) : tag ∈ guards (bypass tag ws) := by
  apply List.mem_dedup.mpr
  exact List.mem_flatMap.mpr ⟨(some tag,(0,1)),List.mem_cons_self,by simp⟩

private theorem eq_singleton {c : Clause Nat} {tag : Literal Nat} (nodup : c.Nodup)
    (only : ∀ l, l ∈ c ↔ l = tag) : c = [tag] := by
  cases c with
  | nil => have h := (only tag).mpr rfl; simp at h
  | cons l tail =>
    obtain rfl : l = tag := (only l).mp List.mem_cons_self
    cases tail with
    | nil => rfl
    | cons x rest =>
      obtain rfl : x = l := (only x).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ((List.nodup_cons.mp nodup).1 List.mem_cons_self).elim

private theorem step_singleton {ws : List Wire} {tag : Literal Nat} {facts : Clause Nat}
    (listed : tag ∈ guards ws) (exactly : ∀ l, keep (condition ws facts) facts l = true ↔ l = tag) :
    step ws facts = [tag] := by
  apply eq_singleton ((List.nodup_dedup _).filter _)
  intro l
  change l ∈ (guards ws).filter (keep (condition ws facts) facts) ↔ l = tag
  rw [List.mem_filter,exactly]
  exact ⟨And.right,fun e => ⟨e.symm ▸ listed,e⟩⟩

theorem saturate_bypass {tag : Literal Nat} {ws : List Wire} (fresh : Fresh tag ws)
    (ordinary : ∀ l : Literal Nat, clash (bySet ws [l]) = false) :
    saturate (bypass tag ws) = [tag] := by
  have first : step (bypass tag ws) [] = [tag] := by
    apply step_singleton (guard_listed tag ws)
    intro l
    simp only [condition_no_pins,keep,List.contains_nil,Bool.false_or,clash_exact]
    change ReachEnd (active (bypass tag ws) ([l] : Clause Nat).contains) ↔ l = tag
    rw [bypass_reaches]
    have silent : ¬ ReachEnd (active ws ([l] : Clause Nat).contains) := by
      intro reaches
      have yes : clash (bySet ws [l]) = true := (clash_exact _).mpr reaches
      rw [ordinary l] at yes
      contradiction
    simp [silent,eq_comm]
  have fixed : step (bypass tag ws) [tag] = [tag] := by
    apply step_singleton (guard_listed tag ws)
    intro l
    simp [keep,condition_bypass fresh,ordinary l]
  have remains (k : Nat) : (step (bypass tag ws))^[k] [tag] = [tag] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,fixed]
  have nonzero := List.length_pos_of_mem (guard_listed tag ws)
  unfold saturate
  cases h : (guards (bypass tag ws)).length with
  | zero => omega
  | succ k => rw [Function.iterate_succ_apply,first,remains]

theorem bypass_solve_total {cap : Nat} {F : Equations} {tag : Literal Nat} {ws : List Wire}
    (fresh : Fresh tag ws) (ordinary : ∀ l : Literal Nat, clash (bySet ws [l]) = false)
    (factored : (Factors.factor cap ws).isSome = true) :
    (solveGraph cap F (bypass tag ws)).isSome = true := by
  apply solveGraph_total_of_factor
  rw [saturate_bypass fresh ordinary,condition_bypass fresh]
  exact factored

end CanonicalResidual.PhaseJoin.GuardPathProjection.Propagation.Bypass
