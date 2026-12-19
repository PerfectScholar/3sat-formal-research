import ResidualAffineFrameFeedbackNative

namespace CanonicalResidual.AffineFrameFeedback.Examples

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineBinaryAbsorption (solveBinary)
open AffineFrameConsequences (hull)
open AffineClauseVolume (Satisfiable)

private def aliases : CNF Nat := [[(1,false),(2,true)],[(2,false),(1,true)]]

private def source (extra : CNF Nat) : CNF Nat :=
  AffineCertificate.rows (1,2,3,false) ++ aliases ++ extra

private def live : CNF Nat := source [[(3,true),(4,true)]]

private def dead : CNF Nat := source [[(3,true),(4,true)],[(3,true),(4,false)]]

theorem aliases_resolve_both_verdicts :
    AffineBinaryAbsorption.decideCNF live = none ∧
    AffineBinaryAbsorption.decideCNF dead = none ∧
    decideCNF live = some true ∧ decideCNF dead = some false := by decide +kernel

private def left : List Nat := [0,1,2]
private def right : List Nat := [3,4,5]

private def excludes (x y : Nat) : Clause Nat := [(x,false),(y,false)]

private def disjointFrame : CNF Nat := left.flatMap fun x => right.map (excludes x)

private def linkedFrame : CNF Nat := disjointFrame.take 8

private def twoParities : XORSAT.System := [⟨left,true⟩,⟨right,true⟩]

private def incompatible : State := (twoParities,disjointFrame)

private def compatible : State := (twoParities,linkedFrame)

private theorem zero_sum (names : List Nat) : (names.map fun _ => false).sum = false := by
  induction names with
  | nil => rfl
  | cons _ tail ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rfl

private theorem odd_has_true (names : List Nat) (a : Nat → Bool)
    (odd : (⟨names,true⟩ : AffineEquation Nat).Holds a) : ∃ v ∈ names, a v = true := by
  by_contra none
  have all : ∀ v ∈ names, a v = false := fun v hv =>
    Bool.eq_false_iff.mpr fun yes => none ⟨v,hv,yes⟩
  have values : names.map a = names.map fun _ => false := List.map_congr_left all
  change (names.map a).sum = true at odd
  rw [values,zero_sum] at odd
  contradiction

theorem cross_exclusions_refute : ¬ Satisfiable incompatible := by
  rintro ⟨a,affine,ordinary⟩
  obtain ⟨x,hx,onX⟩ := odd_has_true left a (affine _ List.mem_cons_self)
  obtain ⟨y,hy,onY⟩ := odd_has_true right a (affine _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have listed : excludes x y ∈ disjointFrame :=
    List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem hy⟩
  have passes := (CNF.eval_eq_true_iff ..).mp ordinary _ listed
  simp [excludes,Clause.eval_cons,Literal.eval,onX,onY] at passes

theorem deleting_one_cross_exclusion_allows_model : Satisfiable compatible := by
  let a (v : Nat) := decide (v = 2 ∨ v = 5)
  exact ⟨a,(AffineRows.test_exact _ a).mp (by decide +kernel),by decide +kernel⟩

private theorem single_true_model {f : CNF Nat} (inside : f ⊆ disjointFrame) (a : Nat → Bool)
    (sparse : ∀ x y, a x = true → a y = true → x = y) : f.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨x,hx,more⟩ := List.mem_flatMap.mp (inside hr)
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp more
  have diff : x ≠ y := by
    simp [left] at hx
    simp [right] at hy
    omega
  cases ax : a x <;> cases ay : a y <;> simp [excludes,Clause.eval_cons,Literal.eval,ax,ay]
  exact diff (sparse x y ax ay)

theorem no_nontrivial_affine_summary {f : CNF Nat} (inside : f ⊆ disjointFrame) (e : AffineEquation Nat) :
    (∀ a, f.eval a = true → e.Holds a) ↔ ∀ a, e.Holds a := by
  refine ⟨?_,fun trivial a _ => trivial a⟩
  intro forced a
  have init : (e.vars.map fun _ => false).sum = e.rhs :=
    forced _ (single_true_model inside (fun _ => false) (by simp))
  have rhs : e.rhs = false := init.symm.trans (zero_sum e.vars)
  have coeff (v : Nat) : XORSAT.coefficient e.vars v = false := by
    have unit := single_true_model inside (fun w => decide (w = v)) (by
      intro x y hx hy
      exact (of_decide_eq_true hx).trans (of_decide_eq_true hy).symm)
    have rhsAt : XORSAT.coefficient e.vars v = e.rhs := forced _ unit
    exact rhsAt.trans rhs
  apply (AffineRows.canonical_eval e (List.nodup_dedup _) (fun v hv => List.mem_dedup.mpr hv) a).mp
  have zero : XORSAT.coefficient e.vars = fun _ => false := funext coeff
  simp [AffineRows.canonical,AffineEquation.Holds,zero,rhs,Bool.zero_eq_false]

theorem both_frames_have_only_trivial_affine_consequences (e : AffineEquation Nat) :
    ((∀ a, disjointFrame.eval a = true → e.Holds a) ↔ ∀ a, e.Holds a) ∧
    ((∀ a, linkedFrame.eval a = true → e.Holds a) ↔ ∀ a, e.Holds a) :=
  ⟨no_nontrivial_affine_summary (fun _ h => h) e,no_nontrivial_affine_summary (List.take_sublist _ _).subset e⟩

set_option maxHeartbeats 1600000 in
theorem same_affine_summary_still_declines :
    hull disjointFrame = hull linkedFrame ∧
      solveBinary (enrich incompatible) = none ∧ solveBinary (enrich compatible) = none := by
  decide +kernel

end CanonicalResidual.AffineFrameFeedback.Examples
