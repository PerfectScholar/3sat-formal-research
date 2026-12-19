import ResidualGuardedParityDelayedSyndromeCNFParityCutPlan
import ResidualCNFParityElimination

/-! Apply the simultaneous XOR substitution to the same numerical all-orders family. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut

open Cslib.Logic.PL
open Cofactor (Assignment)
open CanonicalResidual.ParityElimination (Binding Independent header)

def edgeBinding {m : Nat} (e : Edge m) : Binding :=
  (wireName (.inr e),e.val.1.val,e.val.2.val)

def bindingsBetween {m : Nat} (u v : Fin m) : List Binding :=
  if ordered : u < v then [edgeBinding ⟨(u,v),ordered⟩] else []

def numericBindings (m : Nat) : List Binding :=
  (List.finRange m).flatMap fun u => (List.finRange m).flatMap (bindingsBetween u)

theorem mem_numericBindings {m : Nat} {d : Binding} :
    d ∈ numericBindings m ↔ ∃ e : Edge m, edgeBinding e = d := by
  constructor
  · intro found
    obtain ⟨u,_,row⟩ := List.mem_flatMap.mp found
    obtain ⟨v,_,hit⟩ := List.mem_flatMap.mp row
    unfold bindingsBetween at hit
    split at hit
    · rename_i ordered
      exact ⟨⟨(u,v),ordered⟩,(List.mem_singleton.mp hit).symm⟩
    · exact (List.not_mem_nil hit).elim
  · rintro ⟨e,rfl⟩
    exact List.mem_flatMap.mpr ⟨e.val.1,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨e.val.2,List.mem_finRange _,by simp [bindingsBetween,e.property]⟩⟩

theorem numeric_header (m : Nat) : header (numericBindings m) = numericFormula m := by
  simp only [header,numericBindings,numericFormula,formula,List.flatMap_assoc,List.map_flatMap]
  apply List.flatMap_congr
  intro u _
  apply List.flatMap_congr
  intro v _
  by_cases ordered : u < v
  · simp [bindingsBetween,rowsBetween,ordered,encodeClause,PolarityProjection.xorRows,edgeBinding,wireName]
  · simp [bindingsBetween,rowsBetween,ordered]

theorem lookup_terminal {m v : Nat} (small : v < m) : ParityElimination.lookup (numericBindings m) v = none := by
  apply List.find?_eq_none.mpr
  intro d used
  obtain ⟨e,rfl⟩ := mem_numericBindings.mp used
  have no : (edgeBinding e).1 ≠ v := by
    change m + Nat.pair e.val.1.val e.val.2.val ≠ v
    omega
  simp [no]

private theorem key_injective {m : Nat} {d b : Binding}
    (hd : d ∈ numericBindings m) (hb : b ∈ numericBindings m) (same : d.1 = b.1) : d = b := by
  obtain ⟨e,rfl⟩ := mem_numericBindings.mp hd
  obtain ⟨f,rfl⟩ := mem_numericBindings.mp hb
  have wires : (Sum.inr e : Wire m) = Sum.inr f := wireName_injective m same
  exact congrArg edgeBinding (Sum.inr.inj wires)

theorem numeric_bindings_independent (m : Nat) : Independent (numericBindings m) := by
  constructor
  · intro d used
    cases found : ParityElimination.lookup (numericBindings m) d.1 with
    | none =>
      have refuses := List.find?_eq_none.mp found d used
      simp at refuses
    | some b =>
      have inDefs := List.mem_of_find?_eq_some found
      have read := List.find?_some (p := fun g : Binding => g.1 == d.1) found
      rw [key_injective inDefs used (beq_iff_eq.mp read)]
  · intro d used
    obtain ⟨e,rfl⟩ := mem_numericBindings.mp used
    exact lookup_terminal e.val.1.isLt
  · intro d used
    obtain ⟨e,rfl⟩ := mem_numericBindings.mp used
    exact lookup_terminal e.val.2.isLt

theorem numeric_projection_empty (m : Nat) :
    ParityElimination.project (numericBindings m) (numericFormula m) = [] := by
  have no : CanonicalResidual.ParityElimination.strip (numericBindings m) (numericFormula m) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro row used
    rw [numeric_header]
    simp [used]
  simp [ParityElimination.project,no]

theorem numeric_projection_context (m : Nat) (f : CNF Nat) (a : Assignment) :
    (ParityElimination.project (numericBindings m) (numericFormula m ++ f)).eval a = true ↔
      ∃ model : Assignment, (numericFormula m ++ f).eval model = true ∧
        ∀ v, ParityElimination.lookup (numericBindings m) v = none → model v = a v := by
  apply CanonicalResidual.ParityElimination.project_exact (numeric_bindings_independent m)
  intro row used
  rw [numeric_header] at used
  exact List.mem_append_left _ used

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut.numeric_projection_empty
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.ParityCut.numeric_projection_context
