import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredDenseAutarky

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.Fixture

open Cslib.Logic.PL Cslib.Complexity

private def pair (b c : Bool) : CNF Nat :=
  [[(0,true),(1,b),(2,c)],[(0,false),(1,!b),(2,!c)]]

def source (s : Bool) : CNF Nat :=
  pair true true ++ pair true false ++ pair false true ++ (if s then pair true true else pair false false)

def exampleCNF (s : Bool) : CNF Nat := Padding.pad (source s)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem source_shape (s : Bool) : Ternary (source s) := by
  cases s <;> decide +kernel

theorem source_cover (s : Bool) : NegativeCover (source s) := by
  intro v hv
  have names : (source s).distinctVars = [0,1,2] := by cases s <;> decide +kernel
  rw [names] at hv
  refine ⟨[(0,false),(1,false),(2,false)],?_,?_,?_⟩
  · cases s <;> decide +kernel
  · simpa using hv
  · decide +kernel

theorem same_support :
    (exampleCNF false).map (List.map Prod.fst) = (exampleCNF true).map (List.map Prod.fst) := by
  have names : (source false).distinctVars = (source true).distinctVars := by decide +kernel
  have extra : Padding.attachments (source false) = Padding.attachments (source true) := by
    unfold Padding.attachments
    rw [names]
  simp only [exampleCNF,Padding.pad,List.map_append,extra]
  rfl

theorem previous_misses (s : Bool) : tryRegion (exampleCNF s) = none :=
  Padding.pad_binary_none (source_shape s)

theorem lifted_source_exact (s : Bool) : (source s).Satisfiable ↔ s = true := by
  cases s
  · refine ⟨?_,fun impossible => Bool.noConfusion impossible⟩
    rintro ⟨a,h⟩
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
      simp [source,pair,CNF.eval_cons,Clause.eval_cons,Literal.eval,h0,h1,h2] at h
  · refine ⟨fun _ => rfl,fun _ => ⟨fun v => Decidable.decide (v = 0),?_⟩⟩
    decide +kernel

theorem recovered (s : Bool) :
    UniformAutarky.step (exampleCNF s) true = (source s).relabel Padding.home :=
  step_recovers (source_cover s)

theorem before_after_counts (s : Bool) :
    (exampleCNF s).length = 428 ∧ (UniformAutarky.step (exampleCNF s) true).length = 8 := by
  rw [recovered]
  unfold exampleCNF
  rw [Padding.pad_count]
  cases s <;> decide +kernel

private theorem factored_verdict (s : Bool) :
    evalPhase ((source s).relabel Padding.home) = some s := by
  let f := (source s).relabel Padding.home
  have width : ∀ r ∈ f,r.length ≤ 3 := by dsimp only [f]; cases s <;> decide +kernel
  have common : ∀ r ∈ f,6 ∈ r.map Prod.fst := by dsimp only [f]; cases s <;> decide +kernel
  obtain ⟨b,result⟩ := Option.isSome_iff_exists.mp
    (complete_if_local_hits width (fun q hq => ⟨6,fun r hr _ => common r (scope_rows hq hr)⟩))
  have iffAnswer := (eval_sound result).trans
    ((CNF.satisfiable_relabel Padding.home_injective (source s)).trans (lifted_source_exact s))
  have same := Bool.eq_iff_iff.mpr iffAnswer
  exact result.trans (congrArg some same)

theorem early_answers (s : Bool) : attemptCNF (exampleCNF s) = some s := by
  unfold attemptCNF
  rw [recovered]
  simp [staged,factored_verdict]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.Fixture

