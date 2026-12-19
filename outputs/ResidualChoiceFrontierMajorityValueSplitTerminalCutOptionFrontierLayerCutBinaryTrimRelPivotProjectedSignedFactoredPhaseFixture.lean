import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredPhaseNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Fixture

open Cslib.Logic.PL Cslib.Complexity

def nae (x : Lit) (y : Lit) (z : Lit) : CNF Nat :=
  [[x,y,z],[(x.1,!x.2),(y.1,!y.2),(z.1,!z.2)]]

private def group (b c : Bool) : CNF Nat := nae (0,true) (1,b) (2,c)
private def independent : CNF Nat := nae (3,true) (4,true) (5,true)

def negative : CNF Nat :=
  group true true ++ group true false ++ group false true ++ group false false ++ independent

def positive : CNF Nat :=
  group true true ++ group true false ++ group false true ++ group true true ++ independent

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem same_support : negative.map (List.map Prod.fst) = positive.map (List.map Prod.fst) := rfl

theorem no_global_pivot : leaf negative = none ∧ leaf positive = none := by decide +kernel

private def fixture (s : Bool) : CNF Nat := if s then positive else negative

private def block (n : Nat) : Bool := decide (n < 3)

private theorem split_model (s : Bool) : (Component.links (Component.union (fixture s,[]))).eval block = true := by
  cases s <;> decide +kernel

private theorem row_pivot (s : Bool) : ∀ r ∈ fixture s, ∀ l ∈ r,
    r.contains (if block l.1 then (0,true) else (3,true)) = true ∨
      r.contains (if block l.1 then (0,false) else (3,false)) = true := by
  cases s <;> decide +kernel

private theorem completed (s : Bool) : (evalPhase (fixture s)).isSome = true := by
  apply complete_if_local_hits
  · cases s <;> decide +kernel
  · intro q hq
    obtain ⟨zone,used,rfl⟩ := List.mem_map.mp hq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    refine ⟨if block u then 0 else 3,?_⟩
    intro c hc _
    obtain ⟨inF,l,inRow,atZone⟩ := TwoTerminal.mem_local.mp hc
    have same := (Component.zone_mem.mp atZone).2 block (split_model s)
    rcases row_pivot s c inF l inRow with plus | minus
    · have present := List.contains_iff_mem.mp plus
      rw [← same] at present
      exact List.mem_map.mpr ⟨_,present,by cases block u <;> rfl⟩
    · have present := List.contains_iff_mem.mp minus
      rw [← same] at present
      exact List.mem_map.mpr ⟨_,present,by cases block u <;> rfl⟩

private theorem negative_unsat : ¬ negative.Satisfiable := by
  rintro ⟨a,h⟩
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [negative,group,nae,CNF.eval_cons,Clause.eval_cons,Literal.eval,h0,h1,h2] at h

private theorem positive_sat : positive.Satisfiable := by
  refine ⟨fun v => decide (v = 0 ∨ v = 3),?_⟩
  decide +kernel

theorem factored_verdicts : evalPhase negative = some false ∧ evalPhase positive = some true := by
  constructor
  · obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp (completed false)
    cases b
    · exact h
    · exact (negative_unsat ((eval_sound h).mp rfl)).elim
  · obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp (completed true)
    cases b
    · exact (by simpa using (eval_sound h).mpr positive_sat : False).elim
    · exact h

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Fixture

