import ResidualAffineBoundarySyndromeGuardPathFactorsNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.Propagation

open Cslib.Logic.PL
open Cofactor (Assignment)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
  (Wire ReachEnd active on active_mono bySet clash clash_exact guards reach_mono)

set_option maxHeartbeats 550000
set_option maxRecDepth 3000

attribute [local irreducible] clash

def flip (l : Literal Nat) : Literal Nat := (l.1,!l.2)

def Fits (a : Assignment) (facts : Clause Nat) : Prop :=
  ∀ l ∈ facts, l.eval a = true

def enabled (a : Assignment) (l : Literal Nat) : Bool := !l.eval a

def Feasible (ws : List Wire) (a : Assignment) : Prop := ¬ ReachEnd (active ws (enabled a))

theorem flip_eval (a : Assignment) (l : Literal Nat) : (flip l).eval a = !(l.eval a) := by
  rcases l with ⟨i,b⟩
  cases b <;> cases h : a i <;> simp [flip,Literal.eval,h]

def update (facts : Clause Nat) (w : Wire) : Option Wire :=
  match w.1 with
  | none => some w
  | some l =>
    if facts.contains l then none
    else if facts.contains (flip l) then some (none,w.2)
    else some w

def condition (ws : List Wire) (facts : Clause Nat) : List Wire :=
  ws.filterMap (update facts)

private theorem active_cons (w : Wire) (tail : List Wire) (flag : Literal Nat → Bool) :
    active (w :: tail) flag = if on flag w.1 then w.2 :: active tail flag else active tail flag := by
  cases h : on flag w.1 <;> simp [active,h]

private theorem condition_cons (w : Wire) (tail : List Wire) (facts : Clause Nat) :
    condition (w :: tail) facts = match update facts w with
      | none => condition tail facts
      | some kept => kept :: condition tail facts := by
  cases h : update facts w <;> simp only [condition,List.filterMap_cons,h]

theorem condition_exact {ws : List Wire} {facts : Clause Nat} {a : Assignment} (fits : Fits a facts) :
    active (condition ws facts) (enabled a) = active ws (enabled a) := by
  induction ws with
  | nil => rfl
  | cons w tail ih =>
    rw [condition_cons,active_cons]
    rcases w with ⟨_ | l,e⟩
    · change active ((none,e) :: condition tail facts) (enabled a) = e :: active tail (enabled a)
      rw [active_cons]
      exact congrArg (e :: ·) ih
    · cases h : facts.contains l with
      | true =>
        have lit := fits l (List.contains_iff_mem.mp h)
        simpa only [update,Prod.fst,h,ite_true,on,Option.elim_some,enabled,lit,Bool.not_true,
          Bool.false_eq_true,ite_false] using ih
      | false =>
        cases k : facts.contains (flip l) with
        | false =>
          simp only [update,h,k,Bool.false_eq_true,ite_false,active_cons,ih]
        | true =>
          have lit := fits (flip l) (List.contains_iff_mem.mp k)
          have eOn : enabled a l = true := by simpa only [enabled,flip_eval] using lit
          simpa only [update,Prod.fst,h,k,Bool.false_eq_true,ite_true,ite_false,active_cons,
            on,Option.elim_some,Option.elim_none,eOn] using congrArg (e :: ·) ih

theorem single_sound {ws : List Wire} {l : Literal Nat} {a : Assignment} (ok : Feasible ws a)
    (closes : clash (bySet ws [l]) = true) : l.eval a = true := by
  by_contra missing
  have only : enabled a l = true := by
    simp [enabled,Bool.eq_false_iff.mpr missing]
  have route := (clash_exact _).mp closes
  have sub := active_mono ws (left := ([l] : Clause Nat).contains) (right := enabled a) (fun x hx => by
    have same := List.mem_singleton.mp (List.contains_iff_mem.mp hx)
    exact same.symm ▸ only)
  exact ok (reach_mono sub route)

def keep (ws : List Wire) (facts : Clause Nat) (l : Literal Nat) : Bool :=
  facts.contains l || clash (bySet ws [l])

def step (ws : List Wire) (facts : Clause Nat) : Clause Nat :=
  let reduced := condition ws facts
  (guards ws).filter (keep reduced facts)

theorem step_sublist (ws : List Wire) (facts : Clause Nat) : (step ws facts).Sublist (guards ws) :=
  List.filter_sublist

theorem step_includes {ws : List Wire} {facts : Clause Nat} (catalog : facts.Sublist (guards ws)) :
    facts.Sublist (step ws facts) := by
  let accept := keep (condition ws facts) facts
  have yes (l : Literal Nat) (mem : l ∈ facts) : accept l = true := by
    change (facts.contains l || clash (bySet (condition ws facts) [l])) = true
    simp only [List.contains_iff_mem.mpr mem,Bool.true_or]
  have stable : facts.filter accept = facts := List.filter_eq_self.mpr yes
  change facts.Sublist ((guards ws).filter accept)
  simpa only [stable] using catalog.filter accept

theorem step_sound {ws : List Wire} {facts : Clause Nat} {a : Assignment}
    (ok : Feasible ws a) (fits : Fits a facts) : Fits a (step ws facts) := by
  intro l mem
  have test := (List.mem_filter.mp mem).2
  change (facts.contains l || clash (bySet (condition ws facts) [l])) = true at test
  rw [Bool.or_eq_true] at test
  rcases test with old | new
  · exact fits l (List.contains_iff_mem.mp old)
  · have residual : Feasible (condition ws facts) a := by
      unfold Feasible
      rw [condition_exact fits]
      exact ok
    exact single_sound residual new

def saturate (ws : List Wire) : Clause Nat := (step ws)^[(guards ws).length] []

theorem iterate_sublist (ws : List Wire) (k : Nat) :
    ((step ws)^[k] []).Sublist (guards ws) := by
  cases k with
  | zero => exact List.nil_sublist _
  | succ k => rw [Function.iterate_succ_apply']; exact step_sublist .. 

theorem saturate_sound {ws : List Wire} {a : Assignment} (ok : Feasible ws a) : Fits a (saturate ws) := by
  have holds (k : Nat) : Fits a ((step ws)^[k] []) := by
    induction k with
    | zero => simp [Fits]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact step_sound ok ih
  exact holds _

private theorem iterate_steady {ws : List Wire} {facts : Clause Nat} (same : step ws facts = facts)
    (k : Nat) : (step ws)^[k] facts = facts := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,same]

private theorem iterate_fixed {ws : List Wire} {facts : Clause Nat} {k : Nat}
    (catalog : facts.Sublist (guards ws)) (enough : (guards ws).length ≤ facts.length + k) :
    step ws ((step ws)^[k] facts) = (step ws)^[k] facts := by
  induction k generalizing facts with
  | zero =>
    have stable := step_includes catalog
    have ordered := stable.length_le
    have max := (step_sublist ws facts).length_le
    exact (stable.eq_of_length (by simp at enough; omega)).symm
  | succ k ih =>
    by_cases same : step ws facts = facts
    · rw [iterate_steady same]
      exact same
    · have bigger : facts.length < (step ws facts).length := by
        have sub := step_includes catalog
        refine lt_of_le_of_ne sub.length_le ?_
        intro lengths
        exact same (sub.eq_of_length lengths).symm
      simp only [Function.iterate_succ_apply]
      exact ih (step_sublist ws facts) (by omega)

theorem saturate_fixed (ws : List Wire) : step ws (saturate ws) = saturate ws :=
  iterate_fixed (List.nil_sublist _) (by simp)

theorem saturation_contains_single {ws : List Wire} {l : Literal Nat} (seen : l ∈ guards ws)
    (h : clash (bySet (condition ws (saturate ws)) [l]) = true) : l ∈ saturate ws := by
  rw [← saturate_fixed ws]
  apply List.mem_filter.mpr
  exact ⟨seen,by simp [keep,h]⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.Propagation
