import ResidualCNFParityElimination

/-! Acyclic XOR definitions with unobserved outputs can be removed without inlining. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Logic.PL
open PhaseJoin.Cofactor (Assignment)

def PortsEarlier (defs : List Binding) : Prop :=
  ∀ d ∈ defs, d.2.1 < d.1 ∧ d.2.2 < d.1

def UniqueOutputs (defs : List Binding) : Prop :=
  ∀ d ∈ defs, lookup defs d.1 = some d

def Unobserved (defs : List Binding) (f : CNF Nat) : Prop :=
  ∀ v ∈ (strip defs f).vars, lookup defs v = none

def restoreAcyclic (defs : List Binding) (a : Assignment) (v : Nat) : Bool :=
  match lookup defs v with
  | none => a v
  | some d =>
    if _h : d.2.1 < v ∧ d.2.2 < v then
      restoreAcyclic defs a d.2.1 ^^ restoreAcyclic defs a d.2.2
    else a v
termination_by v
decreasing_by
  · exact _h.1
  · exact _h.2

theorem restoreAcyclic_free {defs : List Binding} (a : Assignment) {v : Nat}
    (free : lookup defs v = none) : restoreAcyclic defs a v = a v := by
  rw [restoreAcyclic,free]

theorem restoreAcyclic_header {defs : List Binding} (earlier : PortsEarlier defs)
    (single : UniqueOutputs defs) (a : Assignment) :
    (header defs).eval (restoreAcyclic defs a) = true := by
  apply (CNF.eval_flatMap_eq_true_iff ..).mpr
  intro d seen
  apply (PolarityProjection.xorRows_exact ..).mpr
  conv_lhs =>
    rw [restoreAcyclic,single d seen]
    simp [earlier d seen]

theorem restoreAcyclic_unique {defs : List Binding} (earlier : PortsEarlier defs)
    {a model : Assignment} (headerModel : (header defs).eval model = true)
    (agrees : ∀ v, lookup defs v = none → model v = a v) :
    restoreAcyclic defs a = model := by
  funext v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    cases found : lookup defs v with
    | none => exact (restoreAcyclic_free a found).trans (agrees v found).symm
    | some d =>
      have used := List.mem_of_find?_eq_some found
      have key : d.1 = v := beq_iff_eq.mp (List.find?_some (p := fun b : Binding => b.1 == v) found)
      have ports := earlier d used
      rw [key] at ports
      have localModel := (PolarityProjection.xorRows_exact ..).mp
        ((CNF.eval_flatMap_eq_true_iff ..).mp headerModel d used)
      rw [key] at localModel
      conv_lhs =>
        rw [restoreAcyclic,found]
        simp [ports]
      exact (congrArg₂ Bool.xor (ih _ ports.1) (ih _ ports.2)).trans localModel.symm

private theorem strip_model {defs : List Binding} {f : CNF Nat} {a : Assignment}
    (model : f.eval a = true) : (strip defs f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp used).1

theorem strip_acyclic_exact {defs : List Binding} {f : CNF Nat} (earlier : PortsEarlier defs)
    (single : UniqueOutputs defs) (unobserved : Unobserved defs f) (a : Assignment) :
    (strip defs f).eval a = true ↔
      ∃ model : Assignment, f.eval model = true ∧ ∀ v, lookup defs v = none → model v = a v := by
  constructor
  · intro good
    let model := restoreAcyclic defs a
    have body : (strip defs f).eval model = true := by
      rwa [CNF.eval_congr (fun v used => restoreAcyclic_free a (unobserved v used))]
    have head := (CNF.eval_eq_true_iff ..).mp (restoreAcyclic_header earlier single a)
    refine ⟨model,(CNF.eval_eq_true_iff ..).mpr ?_,fun _ off => restoreAcyclic_free a off⟩
    intro r used
    by_cases known : r ∈ header defs
    · exact head r known
    · have kept : r ∈ strip defs f := by
        apply List.mem_filter.mpr
        exact ⟨used,by simp [known]⟩
      exact (CNF.eval_eq_true_iff ..).mp body r kept
  · rintro ⟨model,yes,agrees⟩
    have good := strip_model (defs := defs) yes
    rwa [← CNF.eval_congr (fun v used => agrees v (unobserved v used))]

theorem strip_acyclic_sat {defs : List Binding} {f : CNF Nat} (earlier : PortsEarlier defs)
    (single : UniqueOutputs defs) (unobserved : Unobserved defs f) :
    (strip defs f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨model,good,_⟩ := (strip_acyclic_exact earlier single unobserved a).mp yes
    exact ⟨model,good⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,strip_model yes⟩

theorem strip_acyclic_sublist (defs : List Binding) (f : CNF Nat) : (strip defs f).Sublist f :=
  List.filter_sublist

end CanonicalResidual.ParityElimination

#print axioms CanonicalResidual.ParityElimination.restoreAcyclic_unique
#print axioms CanonicalResidual.ParityElimination.strip_acyclic_exact
