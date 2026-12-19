import ResidualBinaryFrameSharedProjectionNative

/-! Repeating projection and affine absorption reaches a fixed set of rows after one pass. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)

theorem project_mem_iff {s : State} (width : ∀ c ∈ s.2, c.length ≤ 2) (r : Clause Nat) :
    r ∈ project s ↔ r.length ≤ 2 ∧ (∀ l ∈ r, l.1 ∈ interface s) ∧
      ∀ a, s.2.eval a = true → r.eval a = true := by
  unfold project
  rw [List.mem_filter,BinaryCoreSummary.catalog_spec]
  constructor
  · rintro ⟨⟨short,names⟩,accepted⟩
    exact ⟨short,names,(clauseCheck_exact width r short).mp accepted⟩
  · rintro ⟨short,names,forced⟩
    exact ⟨⟨short,names⟩,(clauseCheck_exact width r short).mpr forced⟩

theorem trim_mem_iff {s : State} (width : ∀ c ∈ s.2, c.length ≤ 2) (r : Clause Nat) :
    r ∈ (trim s).2 ↔ (r.length ≤ 2 ∧ (∀ l ∈ r, l.1 ∈ interface s) ∧
      ∀ a, s.2.eval a = true → r.eval a = true) ∧ ConsequenceClosure.affineImplies s.1 r = false := by
  change r ∈ (project s).filter (fun c => !ConsequenceClosure.affineImplies s.1 c) ↔ _
  rw [List.mem_filter,project_mem_iff width,Bool.not_eq_true']

theorem trim_interface_scope (s : State) : (trim s).2.vars ⊆ interface s := by
  intro v used
  obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp used
  exact (project_row (List.mem_filter.mp hc).1).2 (v,b) hb

private theorem trim_implied {s : State} (width : ∀ c ∈ s.2, c.length ≤ 2) {a : Nat → Bool}
    (model : s.2.eval a = true) : (trim s).2.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  exact ((trim_mem_iff width r).mp hr).1.2.2 a model

theorem trim_fixed_rows {s : State} (width : ∀ c ∈ s.2, c.length ≤ 2) (r : Clause Nat) :
    r ∈ (trim (trim s)).2 ↔ r ∈ (trim s).2 := by
  rw [trim_mem_iff (trim_width s),trim_mem_iff width]
  constructor
  · rintro ⟨⟨short,scope,consequence⟩,retained⟩
    refine ⟨⟨short,fun l hl => trim_interface_scope s ((mem_interface (trim s) _).mp (scope l hl)).1,?_⟩,retained⟩
    exact fun a model => consequence a (trim_implied width model)
  · rintro ⟨⟨short,scope,consequence⟩,retained⟩
    have present := (trim_mem_iff width r).mpr ⟨⟨short,scope,consequence⟩,retained⟩
    refine ⟨⟨short,?_,fun a model => (CNF.eval_eq_true_iff ..).mp model r present⟩,retained⟩
    intro l hl
    apply (mem_interface (trim s) _).mpr
    exact ⟨CNF.mem_vars.mpr ⟨r,present,l.2,by simpa using hl⟩,((mem_interface s _).mp (scope l hl)).2⟩

private theorem iter_width {s : State} (width : ∀ c ∈ s.2, c.length ≤ 2) (n : Nat) :
    ∀ c ∈ (trim^[n] s).2, c.length ≤ 2 := by
  cases n with
  | zero => exact width
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact trim_width _

theorem trim_iteration_rows {s : State} (width : ∀ c ∈ s.2, c.length ≤ 2) (n : Nat) (r : Clause Nat) :
    r ∈ (trim^[n+1] s).2 ↔ r ∈ (trim s).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have pair : trim^[n+1+1] s = trim (trim (trim^[n] s)) := by
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    calc
      _ ↔ r ∈ (trim (trim^[n] s)).2 := by rw [pair,trim_fixed_rows (iter_width width n)]
      _ ↔ r ∈ (trim^[n+1] s).2 := by rw [Function.iterate_succ_apply']
      _ ↔ _ := ih

end CanonicalResidual.BinaryFrameMonomials.SharedProjection
