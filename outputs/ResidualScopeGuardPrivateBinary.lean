import BinaryCoreBarrier
import CslibFrontier.Logics.Propositional.CNF.Eval
import ResidualSemanticMinorityGuardNative

/-! Exact boundary projection of a binary theory using clause denials. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardPrivate

open Cslib.Logic.PL Cslib.Complexity GuardedCoreProjection BoundaryStates LocalWitnessRepair
open SemanticMinorityGuards (deny deny_eval)

def rejects (f : CNF Nat) (c : Clause Nat) : Bool := !TwoSAT.solve (deny (f,c))

def summary (f : CNF Nat) (names : List Nat) : CNF Nat :=
  (BinaryCoreSummary.catalog names).filter (rejects f)

theorem rejects_exact {f : CNF Nat} (narrow : ∀ r ∈ f, r.length ≤ 2) (c : Clause Nat) :
    rejects f c = true ↔ ∀ a : Nat → Bool, f.eval a = true → c.eval a = true := by
  have width : ∀ r ∈ deny (f,c), r.length ≤ 2 := by
    intro r used
    rcases List.mem_append.mp used with first | last
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp first
      simp
    · exact narrow r last
  have solve := (TwoSAT.solve_eq_true_iff_mem (deny (f,c))).trans (and_iff_right width)
  constructor
  · intro checked a yes
    by_contra failed
    have hit := solve.mpr ⟨a,(deny_eval (f,c) a).mpr ⟨yes,Bool.eq_false_of_not_eq_true failed⟩⟩
    simp [rejects,hit] at checked
  · intro consequence
    apply Bool.eq_true_of_not_eq_false
    intro failed
    have hit : TwoSAT.solve (deny (f,c)) = true := by simpa [rejects] using failed
    obtain ⟨a,model⟩ := solve.mp hit
    obtain ⟨base,row⟩ := (deny_eval (f,c) a).mp model
    have yes := consequence a base
    simp [row] at yes

theorem summary_same {f : CNF Nat} (narrow : ∀ r ∈ f, r.length ≤ 2)
    {names : List Nat} (inside : names ⊆ f.vars) :
    summary f names = BinaryCoreSummary.summary (modelTable f) names := by
  unfold summary BinaryCoreSummary.summary
  apply List.filter_congr
  intro c candidate
  have inScope := ((BinaryCoreSummary.catalog_spec _ _).mp candidate).2
  apply Bool.eq_iff_iff.mpr
  rw [rejects_exact narrow]
  constructor
  · intro consequence
    exact List.all_eq_true.mpr fun a ha => consequence a (table_sound f ha)
  · intro tested a model
    obtain ⟨b,seen,same⟩ := table_complete f a model
    rw [← Clause.eval_congr (fun l h => same _ (inside (inScope l h)))]
    exact List.all_eq_true.mp tested b seen

theorem summary_exact {f : CNF Nat} (narrow : ∀ r ∈ f, r.length ≤ 2)
    {names : List Nat} (inside : names ⊆ f.vars) (a : Nat → Bool) :
    (summary f names).eval a = true ↔ Projects f names a := by
  rw [summary_same narrow inside]
  exact (BinaryCoreSummary.exactCheck_iff f names inside).mp
    (BinaryCoreSummary.exact_if_majority f names inside
      (BinaryCoreSummary.projected_majority f names narrow)) a

theorem summary_row {f : CNF Nat} {names : List Nat} {c : Clause Nat} (used : c ∈ summary f names) :
    c.length ≤ 2 ∧ ∀ l ∈ c, l.1 ∈ names :=
  (BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp used).1

theorem summary_length (f : CNF Nat) (names : List Nat) :
    (summary f names).length ≤ 1 + 2 * names.length + 4 * names.length ^ 2 := by
  rw [← BinaryCoreSummary.catalog_length]
  exact List.length_filter_le _ _

end CanonicalResidual.PinSummary.ExteriorScope.GuardPrivate
