import ResidualCNFParityEliminationDiscover
import ResidualGuardedParityDelayedSyndromeCNFParityCutElimination

/-! The discovered projection tolerates clause reordering and clause duplication. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Logic.PL

theorem header_members {defs others : List Binding} (same : ∀ d, d ∈ defs ↔ d ∈ others) :
    ∀ r, r ∈ header defs ↔ r ∈ header others := by
  intro r
  simp only [header,List.mem_flatMap,same]

theorem independent_of_members {defs others : List Binding}
    (valid : Independent defs) (same : ∀ d, d ∈ defs ↔ d ∈ others) : Independent others := by
  have absent (v : Nat) (no : lookup defs v = none) : lookup others v = none := by
    apply List.find?_eq_none.mpr
    intro d used
    exact List.find?_eq_none.mp no d ((same _).mpr used)
  constructor
  · intro d used
    cases found : lookup others d.1 with
    | none => have impossible := List.find?_eq_none.mp found d used; simp at impossible
    | some b =>
      have known := (same b).mpr (List.mem_of_find?_eq_some found)
      have hit := List.find?_some (p := fun d' : Binding => d'.1 == d.1) found
      have eq := beq_iff_eq.mp hit
      have checked := valid.output b known
      rw [eq,valid.output d ((same d).mpr used)] at checked
      rw [Option.some.inj checked]
  · exact fun d used => absent _ (valid.left d ((same d).mpr used))
  · exact fun d used => absent _ (valid.right d ((same d).mpr used))

theorem discover_same_clauses (defs : List Binding) (f : CNF Nat)
    (ordered : ∀ d ∈ defs, d.2.1 < d.2.2 ∧ d.2.2 < d.1)
    (same : ∀ r, r ∈ f ↔ r ∈ header defs) : ∀ d, d ∈ discover f ↔ d ∈ defs := by
  have seeds : ∀ d, d ∈ f.flatMap seed ↔ d ∈ defs := by
    intro d
    rw [← seeds_header defs ordered]
    simp only [List.mem_flatMap,same]
  intro d
  rw [discover,List.mem_filter,seeds]
  constructor
  · exact And.left
  · intro used
    refine ⟨used,(bindingPresent_iff _ _).mpr ?_⟩
    intro r single
    obtain ⟨e,one,hit⟩ := List.mem_flatMap.mp single
    have equal := List.mem_singleton.mp one
    subst e
    exact (same r).mpr (List.mem_flatMap.mpr ⟨d,used,hit⟩)

theorem autoProject_same_clauses (defs : List Binding) (f : CNF Nat) (valid : Independent defs)
    (ordered : ∀ d ∈ defs, d.2.1 < d.2.2 ∧ d.2.2 < d.1)
    (same : ∀ r, r ∈ f ↔ r ∈ header defs) : autoProject f = [] := by
  let found := discover f
  have kept := discover_same_clauses defs f ordered same
  have equality (r : Clause Nat) : r ∈ f ↔ r ∈ header found :=
    (same r).trans (header_members (fun d => (kept d).symm) r)
  have checked : validate found f = true :=
    (validate_exact ..).mpr ⟨independent_of_members valid (fun d => (kept d).symm),
      fun {_} used => (equality _).mpr used⟩
  have width : ∀ r ∈ f, r.length ≤ 3 := by
    intro r used
    obtain ⟨d,_,rows⟩ := List.mem_flatMap.mp ((same r).mp used)
    simp only [PolarityProjection.xorRows,List.mem_cons,List.not_mem_nil,or_false] at rows
    rcases rows with rfl | rfl | rfl | rfl <;> simp
  have removed : strip found f = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    simp [(equality r).mp used]
  change checkedProjectThree found f = []
  simp [checkedProjectThree,checked,projectThree_eq _ _ width,project,removed]

end CanonicalResidual.ParityElimination

namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut

open Cslib.Logic.PL

theorem numeric_autoProject_same_clauses (m : Nat) (f : CNF Nat)
    (same : ∀ r, r ∈ f ↔ r ∈ numericFormula m) : ParityElimination.autoProject f = [] := by
  apply ParityElimination.autoProject_same_clauses (numericBindings m) f (numeric_bindings_independent m)
  · intro d found
    obtain ⟨e,rfl⟩ := mem_numericBindings.mp found
    have ends : e.val.1.val < e.val.2.val := e.property
    have top := e.val.2.isLt
    change e.val.1.val < e.val.2.val ∧ e.val.2.val < m + Nat.pair e.val.1.val e.val.2.val
    exact ⟨ends,by omega⟩
  · simpa only [numeric_header] using same

theorem numeric_autoProject_empty (m : Nat) : ParityElimination.autoProject (numericFormula m) = [] :=
  numeric_autoProject_same_clauses m _ (fun _ => Iff.rfl)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut

#print axioms CanonicalResidual.ParityElimination.autoProject_same_clauses
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut.numeric_autoProject_same_clauses
