import ResidualAffineBoundarySyndromeGuardPathPropagation

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.Propagation

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseLearning (pin)
open AffineClauseVolume (Satisfiable pin_holds)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (holds_agree)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
  (Wire ReachEnd active bySet clash clash_exact active_mono reach_mono Agree valid decoded decode_exact)

set_option maxHeartbeats 1450000

def extendFrame (F : Equations) (facts : Clause Nat) : Equations := facts.map pin ++ F

theorem extendFrame_exact (F : Equations) (facts : Clause Nat) (a : Assignment) :
    (extendFrame F facts).Holds a ↔ Fits a facts ∧ F.Holds a := by
  simp only [extendFrame,AffineSystem.Holds,List.forall_mem_append,List.forall_mem_map,
    pin_holds,Fits,Literal.eval_eq_true_iff]

def HasModel (F : Equations) (ws : List Wire) : Prop :=
  ∃ a : Assignment, F.Holds a ∧ Feasible ws a

def reduced (cap : Nat) (F : Equations) (ws : List Wire) : Option Bool :=
  if !XORSAT.solve F || clash (bySet ws []) then some false
  else (Factors.factor cap ws).map (Factors.solveCuts cap F)

theorem reduced_exact {cap : Nat} {F : Equations} {ws : List Wire} {b : Bool}
    (found : reduced cap F ws = some b) : b = true ↔ HasModel F ws := by
  unfold reduced at found
  split at found
  · rename_i failed
    obtain rfl := Option.some.inj found
    refine ⟨by simp,?_⟩
    rintro ⟨a,frame,safe⟩
    rw [Bool.or_eq_true] at failed
    rcases failed with affine | constant
    · have yes := (XORSAT.solve_eq_true_iff F).mpr ⟨a,frame⟩
      simp [yes] at affine
    · have path := (clash_exact _).mp constant
      have sub := active_mono ws (left := ([] : Clause Nat).contains) (right := enabled a) (by simp)
      exact (safe (reach_mono sub path)).elim
  · cases h : Factors.factor cap ws with
    | none => simp [h] at found
    | some fs =>
      have eq : Factors.solveCuts cap F fs = b := by simpa only [h,Option.map_some,Option.some.injEq] using found
      rw [← eq,Factors.solveCuts_exact (Factors.factor_shape h)]
      constructor
      · rintro ⟨a,frame,localModel⟩
        exact ⟨a,frame,(Factors.factor_exact h a).mp localModel⟩
      · rintro ⟨a,frame,safe⟩
        exact ⟨a,frame,(Factors.factor_exact h a).mpr safe⟩

theorem reduced_total_of_factor {cap : Nat} {F : Equations} {ws : List Wire}
    (h : (Factors.factor cap ws).isSome = true) : (reduced cap F ws).isSome = true := by
  unfold reduced
  split
  · rfl
  · cases hh : Factors.factor cap ws with
    | none => simp [hh] at h
    | some _ => rfl

def solveGraph (cap : Nat) (F : Equations) (ws : List Wire) : Option Bool :=
  let facts := saturate ws
  reduced cap (extendFrame F facts) (condition ws facts)

theorem solveGraph_exact {cap : Nat} {F : Equations} {ws : List Wire} {b : Bool}
    (found : solveGraph cap F ws = some b) : b = true ↔ HasModel F ws := by
  apply (reduced_exact found).trans
  constructor
  · rintro ⟨a,frame,safe⟩
    obtain ⟨fits,prior⟩ := (extendFrame_exact ..).mp frame
    refine ⟨a,prior,?_⟩
    unfold Feasible at safe ⊢
    rwa [condition_exact fits] at safe
  · rintro ⟨a,frame,safe⟩
    have facts := saturate_sound safe
    refine ⟨a,(extendFrame_exact ..).mpr ⟨facts,frame⟩,?_⟩
    unfold Feasible
    rwa [condition_exact facts]

theorem solveGraph_total_of_factor {cap : Nat} {F : Equations} {ws : List Wire}
    (h : (Factors.factor cap (condition ws (saturate ws))).isSome = true) :
    (solveGraph cap F ws).isSome = true :=
  reduced_total_of_factor h

def solveAt (cap : Nat) (q : State) (extra : List Nat) : Option Bool :=
  let ns := visible q.1 extra
  if valid ns q.2 then solveGraph cap q.1 (decoded ns q.2) else none

theorem solveAt_exact {cap : Nat} {q : State} {extra : List Nat} {b : Bool}
    (found : solveAt cap q extra = some b) : b = true ↔ Satisfiable q := by
  simp only [solveAt] at found
  split at found
  · rename_i ready
    apply (solveGraph_exact found).trans
    constructor
    · rintro ⟨a,frame,model⟩
      obtain ⟨v,agree,body⟩ := (decode_exact ready a).mp model
      have preserved : q.1.Holds a ↔ q.1.Holds v := by
        apply holds_agree (ns := visible q.1 extra)
        · intro e he l hl
          exact List.mem_append_right _ (XORSAT.mem_labels.mpr ⟨e,he,hl⟩)
        · exact agree
      exact ⟨v,preserved.mp frame,body⟩
    · rintro ⟨a,frame,body⟩
      exact ⟨a,frame,(decode_exact ready a).mpr ⟨a,fun _ _ => rfl,body⟩⟩
  · contradiction

end CanonicalResidual.PhaseJoin.GuardPathProjection.Propagation
