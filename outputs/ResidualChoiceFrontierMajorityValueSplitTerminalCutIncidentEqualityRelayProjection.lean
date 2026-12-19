import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityRelayClosure

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Relay

open SignedSharing (Triple Source rowHolds)
open Merge (Edges)
open Ports.Closure (cleaned tautology)

private theorem projected_row {q out : Query} {ρ : Nat → Nat} (view : Projection q out ρ)
    {p : Nat} {a : Nat → Bool} (star : Source (Pivot.incident out.1 (ρ p)) a)
    {r : Triple} (listed : r ∈ q.1) (mentions : Pivot.mentions (Pivot.rename ρ r) (ρ p) = true) :
    rowHolds r (a ∘ ρ) := by
  change rowHolds (Pivot.rename ρ r) a
  cases test : tautology (Pivot.rename ρ r) with
  | false => exact star _ (List.mem_filter.mpr ⟨view.keeps_row listed test,mentions⟩)
  | true => exact ((tautology_exact ..).mp test).imp (congrArg a) (congrArg a)

theorem Witness.absorbed {q out : Query} {ρ : Nat → Nat} (view : Projection q out ρ)
    (fixed : IncidentEquality.select out = none) {p u v : Nat} (arc : Witness q.1 p u v)
    (known : ρ p = ρ u) : ρ p = ρ v := by
  apply fixed_recognizes_equal fixed
  apply (recognizes_exact ..).mpr
  intro a star
  obtain ⟨z,first,second⟩ := arc
  have one : rowHolds (p,z,v) (a ∘ ρ) := by
    rcases first with r | r
    · exact projected_row view star r (by simp [Pivot.mentions,Pivot.rename])
    · exact (projected_row view star r (by simp [Pivot.mentions,Pivot.rename])).elim Or.inr Or.inl
  have two : rowHolds (v,u,z) (a ∘ ρ) := by
    rcases second with r | r
    · exact projected_row view star r (by simp [Pivot.mentions,Pivot.rename,← known])
    · exact (projected_row view star r (by simp [Pivot.mentions,Pivot.rename,← known])).elim Or.inr Or.inl
  exact Batch.DepthChain.conditional_equality (a ∘ ρ) p u v z one two (congrArg a known)

theorem proposals_absorbed {q out : Query} {ρ : Nat → Nat} (view : Projection q out ρ)
    (fixed : IncidentEquality.select out = none) {p x : Nat} (hit : (p,x) ∈ proposals q.1) : ρ p = ρ x := by
  apply follow (P := fun y => ρ p = ρ y) (proposals_exact.mp hit).2.2 rfl
  intro u v edge prior
  rcases transition_cases edge with ⟨_,rfl⟩ | ⟨_,known⟩ | next
  · rfl
  · exact view.fixed_absorbs fixed known
  · exact next.absorbed view fixed prior

def renamed (q : Query) : Query := Batch.renameQuery q (Batch.aliases (proposals q.1))

def trim (q : Query) : Query := (cleaned q.1,q.2)

def prepare (q : Query) : Query := trim (renamed q)

theorem renamed_reduces (q : Query) : Reduction q (renamed q) (Batch.representative (proposals q.1)) := by
  refine ⟨⟨rfl,rfl⟩,fun x => Batch.representative_min _ (show Merge.Walk (proposals q.1) x x from .refl),?_⟩
  intro target σ stop view x
  have link (u v : Nat) (edge : Merge.Arc (proposals q.1) u v) : σ u = σ v :=
    edge.elim (proposals_absorbed view stop) (fun back => (proposals_absorbed view stop back).symm)
  exact (Merge.walk_eq σ link (Batch.representative_walk (proposals q.1) x)).symm

theorem prepare_reduces (q : Query) : Reduction q (prepare q) (Batch.representative (proposals q.1)) := by
  exact (renamed_reduces q).trans (reduction_cleaned (renamed q))

theorem prepare_pinned (q : Query) : Pinned (prepare q) ↔ Pinned q := by
  rw [← IncidentEquality.core_pinned (prepare q),core_after_reduction (prepare_reduces q),IncidentEquality.core_pinned]

def execute (q : Query) : Query := Batch.execute (prepare q)

theorem execute_eq (q : Query) : execute q = Batch.execute q := by
  simp only [execute,Batch.execute_eq,Batch.core_eq]
  exact core_after_reduction (prepare_reduces q)

def solve (q : Query) : Option Bool := (Wires.solve (execute q)).or (Wires.solve q)

theorem solve_eq (q : Query) : solve q = Batch.solve q := by
  simp only [solve,Batch.solve,execute_eq]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Relay
