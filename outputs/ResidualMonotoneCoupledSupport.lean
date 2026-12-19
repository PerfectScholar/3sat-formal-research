import ResidualMonotoneIrredundantCover
import ResidualMonotoneSupportSource

namespace CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis

open Cslib.Logic.PL
open MonotoneSynthesis (sides)

def crossingNumbered (k : Nat) : CNF Nat :=
  let domain := atoms k
  (List.range k).flatMap fun x => sides.map fun bit =>
    [(domain.idxOf (.choose false [(x, bit)]), false),
     (domain.idxOf (.choose true [(x, !bit)]), false)]

def coupledChecker (k : Nat) : Std.Sat.CNF Nat :=
  ⟨(((numbered k) ++ crossingNumbered k).map Std.Sat.CNF.Clause.ofLiterals).toArray⟩

def coupledDimacs (k : Nat) : String :=
  let rows := numbered k ++ crossingNumbered k
  let body := rows.map fun row =>
    String.intercalate " " (row.map fun (v, sign) => (if sign then "" else "-") ++ toString (v + 1)) ++ " 0\n"
  s!"p cnf {(atoms k).length} {rows.length}\n" ++ String.join body

private theorem crossing_of_model {k} {a : Nat → Bool} (model : (numbered k).eval a = true) :
    (crossingNumbered k).eval a = true := by
  let m (x : Atom) := a ((atoms k).idxOf x)
  have table := table_of_assignment (atom_model_of_numbered model)
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨x, hx, via⟩ := List.mem_flatMap.mp used
  obtain ⟨bit, _, rfl⟩ := List.mem_map.mp via
  have incompatible := cross_unary_no_opposites table hx bit
  by_cases left : m (.choose false [(x, bit)]) = true
  · have right : m (.choose true [(x, !bit)]) = false := Bool.eq_false_iff.mpr fun on => incompatible ⟨left, on⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨((atoms k).idxOf (.choose true [(x, !bit)]), false),
      List.mem_cons_of_mem _ (List.mem_singleton_self _), right⟩
  · have off := Bool.eq_false_iff.mpr left
    exact (Clause.eval_eq_true_iff ..).mpr ⟨((atoms k).idxOf (.choose false [(x, bit)]), false),
      List.mem_cons_self .., off⟩

theorem coupled_eval (k : Nat) (a : Nat → Bool) :
    (coupledChecker k).eval a = (checkerFormula k).eval a := by
  have clause (r : Clause Nat) : (Std.Sat.CNF.Clause.ofLiterals r).eval a = Clause.eval a r := by
    rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff]
    simp [Std.Sat.CNF.Clause.eval, List.any_eq_true]
  have eval : (coupledChecker k).eval a = ((numbered k) ++ crossingNumbered k).eval a := by
    unfold coupledChecker Std.Sat.CNF.eval
    rw [← Array.all_toList]
    simp [CNF.eval, List.all_map, Function.comp_def, clause]
  rw [eval, checker_eval, CNF.eval_append]
  cases state : (numbered k).eval a
  · simp
  · simp [crossing_of_model state]

theorem six_aux_of_coupled_lrat {f : CNF Nat} {aux : Finset Nat} {B : Bool → Finset Nat}
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (verified : Std.Tactic.BVDecide.LRAT.check proof (coupledChecker 5) = true)
    (positive : ExteriorPositive f aux) (exact : RepresentsAll f aux B (fun _ => true))
    (sizes : ∀ i, (B i).card = 6) (width : ∀ r ∈ f, r.length ≤ 3)
    (apart : Pairwise fun i j => Disjoint (B i) (B j)) : 6 ≤ aux.card := by
  have unsat := Std.Tactic.BVDecide.LRAT.check_sound _ _ verified
  exact six_aux_of_checker_unsat (fun a => (coupled_eval 5 a).symm.trans (unsat a))
    positive exact sizes width apart

end CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis.coupled_eval
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis.six_aux_of_coupled_lrat
