import ResidualCNFParityEliminationSupport

/-! A visible clause can test compiled parity supports without distributing the clause. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Logic.PL
open PhaseJoin.Cofactor (Assignment)

theorem support_essential (defs : List Binding) (ports : PortsEarlier defs) (unique : UniqueOutputs defs)
    (v x : Nat) :
    x ∈ supportAt (compileSupports defs) v ↔
      ∃ a b : Assignment, (∀ y, y ≠ x → a y = b y) ∧
        restoreAcyclic defs a v ≠ restoreAcyclic defs b v := by
  constructor
  · intro used
    let support := supportAt (compileSupports defs) v
    let a : Assignment := fun _ => false
    let b : Assignment := fun w => decide (w = x)
    have correct := (compileSupports_correct defs ports unique v).1
    have distinct := compileSupports_distinct defs v
    have aZero : evalSupport support a = false := by
      rw [evalSupport,← List.sum_toFinset a distinct]
      change (support.toFinset.sum fun _ => (0 : Bool)) = 0
      simp
    have bOne : evalSupport support b = true := by
      rw [evalSupport,← List.sum_toFinset b distinct,Finset.sum_eq_single x]
      · simp
      · intro w _ apart
        simp [apart,Bool.zero_eq_false]
      · intro missing
        exact (missing (List.mem_toFinset.mpr used)).elim
    refine ⟨a,b,fun w apart => by simp [a,b,apart],?_⟩
    rw [← correct a,← correct b,aZero,bOne]
    decide
  · rintro ⟨a,b,agree,diff⟩
    by_contra absent
    have correct := (compileSupports_correct defs ports unique v).1
    apply diff
    rw [← correct a,← correct b]
    unfold evalSupport
    exact congrArg List.sum (List.map_congr_left (fun y found => agree y (fun eq => absent (eq ▸ found))))

abbrev ParityLiteral := List Nat × Bool
abbrev ParityCNF := List (List ParityLiteral)

def parityEval (f : ParityCNF) (a : Assignment) : Bool :=
  f.all fun row => row.any fun l => evalSupport l.1 a == l.2

def translateBody (table : SupportTable) (body : CNF Nat) : ParityCNF :=
  body.map fun row => row.map fun l => (supportAt table l.1,l.2)

def compileBody (defs : List Binding) (f : CNF Nat) : ParityCNF :=
  translateBody (compileSupports defs) (strip defs f)

theorem translateBody_eval {defs : List Binding} (ports : PortsEarlier defs) (unique : UniqueOutputs defs)
    (body : CNF Nat) (a : Assignment) :
    parityEval (translateBody (compileSupports defs) body) a = body.eval (restoreAcyclic defs a) := by
  simp only [parityEval,translateBody,CNF.eval,List.all_map,List.any_map,Function.comp_def]
  apply congrArg (List.all body)
  funext row
  apply congrArg (List.any row)
  funext literal
  rw [(compileSupports_correct defs ports unique literal.1).1 a]
  rfl

theorem compileBody_eval {defs : List Binding} (ports : PortsEarlier defs) (unique : UniqueOutputs defs)
    (f : CNF Nat) (a : Assignment) :
    parityEval (compileBody defs f) a = (strip defs f).eval (restoreAcyclic defs a) :=
  translateBody_eval ports unique _ _

theorem compileBody_exact {defs : List Binding} (ports : PortsEarlier defs) (unique : UniqueOutputs defs)
    {f : CNF Nat} (present : header defs ⊆ f) (a : Assignment) :
    parityEval (compileBody defs f) a = true ↔
      ∃ model : Assignment, f.eval model = true ∧ ∀ v, lookup defs v = none → model v = a v := by
  rw [compileBody_eval ports unique]
  constructor
  · intro body
    let model := restoreAcyclic defs a
    have head := (CNF.eval_eq_true_iff ..).mp (restoreAcyclic_header ports unique a)
    refine ⟨model,(CNF.eval_eq_true_iff ..).mpr ?_,fun _ off => restoreAcyclic_free a off⟩
    intro r used
    by_cases defining : r ∈ header defs
    · exact head r defining
    · exact (CNF.eval_eq_true_iff ..).mp body r (List.mem_filter.mpr ⟨used,by simp [defining]⟩)
  · rintro ⟨model,yes,agrees⟩
    have head : (header defs).eval model = true :=
      (CNF.eval_eq_true_iff ..).mpr fun r used => (CNF.eval_eq_true_iff ..).mp yes r (present used)
    rw [restoreAcyclic_unique ports head agrees]
    exact (CNF.eval_eq_true_iff ..).mpr fun r used => (CNF.eval_eq_true_iff ..).mp yes r (List.mem_filter.mp used).1

theorem compileBody_clause_count (defs : List Binding) (f : CNF Nat) :
    (compileBody defs f).length ≤ f.length := by
  simp only [compileBody,translateBody,List.length_map]
  exact List.length_filter_le ..

theorem compileBody_width (defs : List Binding) (f : CNF Nat) (k : Nat)
    (bound : ∀ row ∈ f, row.length ≤ k) : ∀ row ∈ compileBody defs f, row.length ≤ k := by
  intro row used
  obtain ⟨orig,inBody,rfl⟩ := List.mem_map.mp used
  simpa only [List.length_map] using bound orig (List.mem_filter.mp inBody).1

end CanonicalResidual.ParityElimination

#print axioms CanonicalResidual.ParityElimination.support_essential
#print axioms CanonicalResidual.ParityElimination.compileBody_exact
