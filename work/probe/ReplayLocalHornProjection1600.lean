import ResidualLocalHornProjectionNative
import ReplayLocalBinaryProjection1599

namespace CanonicalResidual.LocalClauseRepair.HornProjection.Tests

open Cslib.Logic.PL Cslib.Complexity
open BinaryProjection (Allowed WidthThree family learned_exact phaseTables learned shape bits replaceWith)
open BinaryProjection.Tests (book target boundary_exact)

set_option maxRecDepth 9500
set_option maxHeartbeats 1900000
attribute [local irreducible] prepare chooseRow compile project candidate BinaryProjection.exactCheck

private abbrev ordinary : Job := (book 5,target)

private def boundary : Clause Nat := [(3,true),(4,true),(5,true)]

private theorem disjunction (a : Nat → Bool) : Allowed ordinary a ↔ boundary.eval a = true :=
  boundary_exact 5 (by decide) a

private theorem short : WidthThree ordinary := by simp [WidthThree,book,target]

private def on (i : Nat) (v : Nat) : Bool := v == i

private theorem up : Closed false (Allowed ordinary) := by
  intro a b ha _
  obtain ⟨l,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp ((disjunction a).mp ha)
  have pos : l.2 = true := by
    simp only [boundary,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> rfl
  apply (disjunction _).mpr
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,by simp [mix,bit,pos]⟩

private theorem not_down : ¬ Closed true (Allowed ordinary) := by
  intro closed
  have a : Allowed ordinary (on 3) := (disjunction _).mpr (by decide +kernel)
  have b : Allowed ordinary (on 4) := (disjunction _).mpr (by decide +kernel)
  have yes := (disjunction _).mp (closed _ _ a b)
  have off : boundary.eval (fun v => mix true (on 3 v) (on 4 v)) = false := by decide +kernel
  exact Bool.false_ne_true (off.symm.trans yes)

theorem disjunction_only_dual :
    compile (prepare ordinary) true = none ∧ (compile (prepare ordinary) false).isSome = true := by
  have iffTrue := compile_characterizes_closure (q := ordinary) rfl short true
  have iffFalse := compile_characterizes_closure (q := ordinary) rfl short false
  refine ⟨?_,iffFalse.mpr up⟩
  cases found : compile (prepare ordinary) true with
  | none => rfl
  | some g => exact (not_down (iffTrue.mp (by simp [found]))).elim

private theorem compile_dual_raw : compile (prepare ordinary) false = some (rawWith ordinary (family ordinary)) := by
  have positive : (rawWith ordinary (family ordinary)).all (fun r => r.all Prod.snd) = true := by
    decide +kernel
  have selected : ∀ r ∈ rawWith ordinary (family ordinary),
      chooseRow (phaseTables ordinary (family ordinary)) false r = some r := by
    intro r hr
    have commonEq : common false r = r := by
      apply List.filter_eq_self.mpr
      intro l hl
      have yes := List.all_eq_true.mp (List.all_eq_true.mp positive r hr) l hl
      simp [yes]
    have required : learned (phaseTables ordinary (family ordinary)) r = true :=
      (learned_exact (q := ordinary) rfl short r).mpr
        (fun a valid => (CNF.eval_eq_true_iff ..).mp ((raw_exact ordinary a).mpr valid) r hr)
    simp [chooseRow,options,commonEq,required]
  have exactReports : reports (prepare ordinary) false = (rawWith ordinary (family ordinary)).map some := by
    unfold reports prepare
    exact List.map_congr_left selected
  simp [compile,exactReports,assemble]

theorem replaces_previous_rejection :
    BinaryProjection.exactCheck ordinary = false ∧
      project ordinary = some [boundary] ∧ bits [boundary] < bits ordinary.1 := by
  have prior : BinaryProjection.exactCheck ordinary = false := BinaryProjection.Tests.negative_recognized
  have syntaxOk : shape ordinary = true := by decide +kernel
  have reduced : replaceWith ordinary (canonical ordinary (rawWith ordinary (family ordinary))) = [boundary] := by
    decide +kernel
  have smaller : bits [boundary] < bits ordinary.1 := by decide +kernel
  refine ⟨prior,?_,smaller⟩
  simp [project,syntaxOk,candidate,disjunction_only_dual.1,compile_dual_raw,reduced,smaller]

private def restrictions : CNF Nat := [[(3,false),(4,false)],[(3,false),(5,false)],[(4,false),(5,false)]]

private abbrev exclusive : Job := (book 5 ++ restrictions,target)

private theorem exclusive_exact (a : Nat → Bool) :
    Allowed exclusive a ↔ restrictions.eval a = true ∧ boundary.eval a = true := by
  have frame : exteriorBinary exclusive = restrictions := by decide +kernel
  have emptyFrame : exteriorBinary ordinary = [] := by decide +kernel
  have same : family exclusive = family ordinary := by
    have localEq : nearby exclusive = nearby ordinary := by decide +kernel
    simp only [family,localEq,BinaryProjection.words]
  have part : (∃ p ∈ family ordinary, p.eval a = true) ↔ boundary.eval a = true := by
    simpa only [Allowed,emptyFrame,CNF.eval_nil,eq_self,true_and] using disjunction a
  simp only [Allowed,frame,same,part]

theorem rejects_both_closures : compile (prepare exclusive) true = none ∧
    compile (prepare exclusive) false = none := by
  have width : WidthThree exclusive := by simp [WidthThree,book,target,restrictions]
  have one : Allowed exclusive (on 3) := (exclusive_exact _).mpr (by decide +kernel)
  have two : Allowed exclusive (on 4) := (exclusive_exact _).mpr (by decide +kernel)
  have both (s : Bool) : ¬ Closed s (Allowed exclusive) := by
    intro closed
    have merged := (exclusive_exact _).mp (closed _ _ one two)
    cases s
    · have no : restrictions.eval (fun v => mix false (on 3 v) (on 4 v)) = false := by decide +kernel
      exact Bool.false_ne_true (no.symm.trans merged.1)
    · have no : boundary.eval (fun v => mix true (on 3 v) (on 4 v)) = false := by decide +kernel
      exact Bool.false_ne_true (no.symm.trans merged.2)
  have reject (s : Bool) : compile (prepare exclusive) s = none := by
    cases h : compile (prepare exclusive) s with
    | none => rfl
    | some result =>
      exact (both s ((compile_characterizes_closure (q := exclusive) rfl width s).mp (by simp [h]))).elim
  exact ⟨reject true,reject false⟩

#eval
  let before := ordinary.1
  let after := step before
  (before.length,after.length,bits before,bits after,
    (compile (prepare ordinary) false).isSome,
    (compile (prepare exclusive) true).isSome,
    (compile (prepare exclusive) false).isSome)

end CanonicalResidual.LocalClauseRepair.HornProjection.Tests
