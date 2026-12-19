import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredRegions

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.Fixture

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Region checkLayout specification)

private def frame (opposite : Bool) : CNF Nat :=
  Component.equalityRows 0 2 ++
    (if opposite then [[(1,true),(2,true)],[(2,false),(1,false)]]
      else Component.equalityRows 1 2)

private def arms : CNF Nat :=
  [[(2,true),(3,true),(4,true)],[(2,false),(3,false),(4,false)],
    [(2,true),(5,true),(6,true)],[(2,false),(5,false),(6,false)]]

def board (opposite : Bool) : CNF Nat := frame opposite ++ arms ++ [[(0,true)],[(1,false)]]
def patch : Region := ((0,1),[2,3,4,5,6])

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

theorem same_support : (board false).map (List.map Prod.fst) = (board true).map (List.map Prod.fst) := by
  rfl

theorem layout (s : Bool) : checkLayout true (board s) patch = true := by
  cases s <;> decide +kernel

theorem candidate (s : Bool) :
    patch ∈ TwoTerminal.candidates (board s).distinctVars.length (board s) := by
  have left : 0 ∈ (board s).distinctVars := by cases s <;> decide +kernel
  have right : 1 ∈ (board s).distinctVars := by cases s <;> decide +kernel
  have mid : 2 ∈ (board s).distinctVars := by cases s <;> decide +kernel
  have starts := (TwoTerminal.mem_seeds (q := ((0,1),2))).mpr ⟨left,right,mid⟩
  refine List.mem_map.mpr ⟨((0,1),2),starts,?_⟩
  cases s <;> decide +kernel

private theorem pinned_rows (s x y : Bool) :
    specification (board s) patch.1 patch.2 x y = [[(2,x)],[(2,y != s)]] ++ arms := by
  cases s <;> cases x <;> cases y <;> rfl

private theorem all_phases (s : Bool) (p : Bool × Bool) : (phase (board s,patch) p).isSome = true := by
  unfold phase
  dsimp only
  rw [pinned_rows]
  apply complete_if_local_hits
  · intro c hc
    simp [arms] at hc
    rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · intro q listed
    refine ⟨2,?_⟩
    intro c hc _
    have onBoard := scope_rows listed hc
    simp [arms] at onBoard
    rcases onBoard with (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

theorem complete (s : Bool) : (summarize (board s,patch)).isSome = true := by
  rw [summarize_of_complete _ (fun p _ => all_phases s p)]
  rfl

theorem offered (s : Bool) : (select (board s)).isSome = true := by
  obtain ⟨g,sum⟩ := Option.isSome_iff_exists.mp (complete s)
  exact select_exists (candidate s) (layout s) sum

private def answer (s : Bool) : CNF Nat :=
  if s then [[(0,true),(1,true)],[(0,false),(1,false)]]
  else [[(0,true),(1,false)],[(0,false),(1,true)]]

private theorem exact_phase (s : Bool) (p : Bool × Bool) :
    (specification (board s) patch.1 patch.2 p.1 p.2).Satisfiable ↔ (p.1 != p.2) = s := by
  rcases p with ⟨x,y⟩
  dsimp only
  rw [pinned_rows]
  constructor
  · rintro ⟨a,holds⟩
    have h₁ := (CNF.eval_eq_true_iff ..).mp holds [(2,x)] (by simp)
    have h₂ := (CNF.eval_eq_true_iff ..).mp holds [(2,y != s)] (by simp)
    simp [Clause.eval_cons,Literal.eval,BEq.beq] at h₁ h₂
    cases s <;> cases x <;> cases y <;> simp_all
  · intro h
    let a (v : Nat) : Bool := if v = 2 then x else !x
    refine ⟨a,?_⟩
    cases s <;> cases x <;> cases y <;>
      simp_all [a,arms,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem summary_verdicts (s : Bool) : summarize (board s,patch) = some (answer s) := by
  have values (p : Bool × Bool) : phase (board s,patch) p = some ((p.1 != p.2) == s) := by
    obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp (all_phases s p)
    have eq : b = ((p.1 != p.2) == s) := Bool.eq_iff_iff.mpr
      ((eval_sound h).trans ((exact_phase s p).trans beq_iff_eq.symm))
    exact h.trans (congrArg some eq)
  have entries (p : Bool × Bool) : (phase (board s,patch) p).isSome = true := by rw [values]; rfl
  rw [summarize_of_complete _ (fun p _ => entries p)]
  congr 1
  simp only [encodeTable,table,TwoTerminal.bits,List.map_cons,List.map_nil,values]
  cases s <;> rfl

theorem local_replacement_verdicts (s : Bool) :
    TwoTerminal.finishBinary (replace (board s) (patch,answer s)) = some s := by
  cases s <;> decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.Fixture

