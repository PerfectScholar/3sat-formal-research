import ResidualScopedParallelProjectionNative
import ResidualSemanticSupportTwoPortNeutral

namespace CanonicalResidual.ScopedParallelProjection.Examples

open Cslib.Logic.PL Cslib.Complexity
open ParallelProjection (Presentation)
open SemanticSupport

private def encodeRow (v : Nat) (b c : Bool) : CNF Nat :=
  [[(0,b),(1,c),(v,true)],[(0,b),(1,c),(v,false)]]

private def equal (v : Nat) : CNF Nat := encodeRow v false true ++ encodeRow v true false

private def different (v : Nat) : CNF Nat := encodeRow v true true ++ encodeRow v false false

private def spine : CNF Nat := [[(0,true),(1,true)]]

private def consistent : CNF Nat := spine ++ equal 2 ++ equal 3
private def conflicting : CNF Nat := spine ++ equal 2 ++ different 3

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 12000 in
theorem automatic_non_neutral :
    TwoPortNeutral.prepare 1 consistent = consistent ∧
    TwoPortNeutral.prepare 1 conflicting = conflicting ∧
    runAutomatic 1 consistent = some true ∧ runAutomatic 1 conflicting = some false := by
  decide +kernel

private def overlap : Presentation :=
  ([( [(0,false)] : Clause Nat ),[(1,false)]] ++
    encodeRow 2 true true ++ encodeRow 3 true true ++ encodeRow 4 true true,
   [((0,1),[2,3]),((0,1),[3,4])])

private theorem overlap_valid : Valid 2 overlap := by
  have checked : overlap.2.all (fun q => TwoTerminal.valid 2 overlap.1 q) = true := by decide +kernel
  refine ⟨fun q hq => (TwoTerminal.valid_iff ..).mp (List.all_eq_true.mp checked q hq),?_⟩
  intro q hq
  change q ∈ [((0,1),[2,3]),((0,1),[3,4])] at hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl <;> decide +kernel

theorem genuinely_overlapping (a : Nat → Bool) :
    ParallelProjection.layoutOK 2 overlap = false ∧
      ((ParallelProjection.project 2 overlap).eval a = true ↔ ∃ w : Nat → Bool,
        (∀ v ∉ ParallelProjection.interiors overlap.2, w v = a v) ∧ overlap.1.eval w = true) :=
  ⟨by decide +kernel,project_exact overlap_valid a⟩

private def crossingPorts : Presentation :=
  ([[(0,true)],[(0,false),(1,true)],[(1,false)],[(2,true),(2,false)]],
    [((1,2),[0]),((0,2),[1])])

theorem external_guard_needed :
    crossingPorts.2.all (fun q => TwoTerminal.valid 1 crossingPorts.1 q) = true ∧
      (ParallelProjection.project 1 crossingPorts).Satisfiable ∧ ¬ crossingPorts.1.Satisfiable := by
  refine ⟨by decide +kernel,⟨fun v => v == 1,by decide +kernel⟩,?_⟩
  rintro ⟨a,model⟩
  change CNF.eval a [[(0,true)],[(0,false),(1,true)],[(1,false)],[(2,true),(2,false)]] = true at model
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> simp [CNF.eval_cons,Clause.eval_cons,Literal.eval,h₀,h₁] at model

end CanonicalResidual.ScopedParallelProjection.Examples
