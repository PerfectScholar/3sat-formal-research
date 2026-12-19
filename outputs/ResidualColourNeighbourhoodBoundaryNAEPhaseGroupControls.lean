import ResidualColourNeighbourhoodBoundaryNAEPhaseGroupSolve

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.PhaseGroups

open Cslib.Logic.PL
open Cslib.Complexity (EUThreeSAT)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient

set_option maxRecDepth 7000
set_option maxHeartbeats 850000

def block (offset : Nat) (sign : Bool) : CNF Nat :=
  let x := offset+1
  let y := offset+2
  let z := offset+3
  [[(x,true),(y,true),(0,true)],[(0,false),(y,true),(x,true)],
    [(x,true),(y,false),(z,true)],[(x,true),(y,sign),(z,false)]]

def bridgeControl (sign : Bool) : CNF Nat := block 0 sign ++ block 3 true

private def bridgeBinary (sign : Bool) : CNF Nat :=
  parityRows ((1,2),true) ++
    (parityRows (if sign then ((2,3),false) else ((1,2),false)) ++
      (parityRows ((4,5),true) ++ parityRows ((5,6),false)))

private theorem compile_bridge (sign : Bool) : compile (bridgeControl sign) = bridgeBinary sign := by
  cases sign <;> rfl

theorem binary_groups_erase_shared_reference :
    (((compile (bridgeControl true)).vars).contains 0 = false) ∧
      (((compile (bridgeControl false)).vars).contains 0 = false) ∧
      ((compile (bridgeControl true)).all (fun r => decide (r.length ≤ 2)) = true) ∧
      ((compile (bridgeControl false)).all (fun r => decide (r.length ≤ 2)) = true) := by
  rw [compile_bridge true,compile_bridge false]
  decide

theorem bridge_controls_previous_declines :
    Recovery.solveSource (bridgeControl true) = none ∧ Recovery.solveSource (bridgeControl false) = none := by
  exact ⟨rfl,rfl⟩

private theorem bridge_width (sign : Bool) : (bridgeControl sign).IsExactThreeDistinct := by
  apply (EUThreeSAT.syntaxCheck_iff _).mp
  cases sign <;> decide

private theorem bridge_decided (sign : Bool) : ∃ answer, solveSource (bridgeControl sign) = some answer := by
  let ts := tags (bridgeControl sign)
  have listed : (scopes ts).all (fun w => (codes ts w).length != 1) = true := by
    cases sign <;> decide
  have multi : ∀ w ∈ scopes ts, (codes ts w).length ≠ 1 :=
    fun w hw => bne_iff_ne.mp (List.all_eq_true.mp listed w hw)
  exact Option.isSome_iff_exists.mp (binary_groups_decided (f := bridgeControl sign) multi)

private theorem bridge_positive : (bridgeControl true).NAESatisfiable :=
  ⟨fun v => v == 1 || v == 4,by decide⟩

private theorem bridge_negative : ¬ (bridgeControl false).NAESatisfiable := by
  intro live
  obtain ⟨a,model⟩ := (compiled_sat (bridge_width false)).mpr live
  rw [compile_bridge false] at model
  have bothTrue : [(1,true),(2,true)] ∈ bridgeBinary false := by decide
  have bothFalse : [(1,false),(2,false)] ∈ bridgeBinary false := by decide
  have rises : [(1,false),(2,true)] ∈ bridgeBinary false := by decide
  have falls : [(1,true),(2,false)] ∈ bridgeBinary false := by decide
  have satisfied := (CNF.eval_eq_true_iff ..).mp model
  have h₁ := satisfied _ bothTrue
  have h₂ := satisfied _ bothFalse
  have h₃ := satisfied _ rises
  have h₄ := satisfied _ falls
  cases x : a 1 <;> cases y : a 2 <;>
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,x,y] at h₁ h₂ h₃ h₄

theorem bridge_controls_opposite :
    solveSource (bridgeControl true) = some true ∧ solveSource (bridgeControl false) = some false := by
  obtain ⟨a,pos⟩ := bridge_decided true
  obtain ⟨b,neg⟩ := bridge_decided false
  have yes := (solve_source_exact (f := bridgeControl true) (b := a) (bridge_width true) pos).mpr bridge_positive
  have no : b ≠ true := fun eq =>
    bridge_negative ((solve_source_exact (f := bridgeControl false) (b := b) (bridge_width false) neg).mp eq)
  exact ⟨pos.trans (congrArg some yes),neg.trans (congrArg some (Bool.eq_false_iff.mpr no))⟩

theorem raw_bridge_controls_opposite :
    solveCNF (rawColourQuery (graph (bank (bridgeControl true)))) = some true ∧
      solveCNF (rawColourQuery (graph (bank (bridgeControl false)))) = some false := by
  have left := (EUThreeSAT.syntaxCheck_iff (bridgeControl true)).mp (by decide)
  have right := (EUThreeSAT.syntaxCheck_iff (bridgeControl false)).mp (by decide)
  exact ⟨(raw_image_replay left).trans bridge_controls_opposite.1,
    (raw_image_replay right).trans bridge_controls_opposite.2⟩

private def cycleControl : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(1,true),(2,true),(3,true)],
    [(2,true),(3,true),(4,true)],[(3,true),(4,true),(0,true)]]

private def cycleCompiled : CNF Nat :=
  paired [codeRow (0,1,2) (false,false)] ++
    (paired [codeRow (1,2,3) (false,false)] ++
      (paired [codeRow (2,3,4) (false,false)] ++ paired [codeRow (0,3,4) (false,false)]))

private theorem compile_cycle : compile cycleControl = cycleCompiled := rfl

private theorem compiled_total_at_anchor {c : CNF Nat} {p : Nat}
    (inC : p ∈ c.distinctVars) (decision : (afterAnchor c p).isSome = true) :
    (onCompiled c).isSome = true := by
  cases direct : FactoredPhase.evalPhase c with
  | some b => simp only [onCompiled,direct,Option.orElse_some,Option.isSome_some]
  | none =>
    rw [onCompiled,direct,Option.orElse_none]
    cases result : tryAnchors c with
    | none =>
      have absent := List.findSome?_eq_none_iff.mp result p inC
      rw [absent] at decision
      contradiction
    | some b => rfl

private theorem source_total_of_compiled {f : CNF Nat} (hit : (onCompiled (compile f)).isSome = true) :
    (solveSource f).isSome = true := by
  cases prior : Recovery.solveSource f with
  | none => simpa only [solveSource,prior,Option.orElse_none] using hit
  | some b => simp only [solveSource,prior,Option.orElse_some,Option.isSome_some]

private theorem cycle_anchor_hits : (afterAnchor cycleCompiled 2).isSome = true := by
  let cut := cycleCompiled.restrict 2 true
  have thin : cut.all (fun r => decide (r.length ≤ 3)) = true := by decide
  have hits : cut.all (fun r => decide (r.length ≤ 2 ∨ 0 ∈ r.map Prod.fst)) = true := by decide
  exact FactoredPhase.complete_if_local_hits (f := cut)
    (fun r used => of_decide_eq_true (List.all_eq_true.mp thin r used)) (by
      intro q listed
      refine ⟨0,fun r used large => ?_⟩
      have eligible : r.length ≤ 2 ∨ 0 ∈ r.map Prod.fst :=
        of_decide_eq_true (List.all_eq_true.mp hits r (FactoredPhase.scope_rows listed used))
      exact eligible.resolve_left (Nat.not_le_of_lt large))

theorem overlapping_cycle_decided_after_one_anchor :
    Recovery.solveSource cycleControl = none ∧
      solveCNF (rawColourQuery (graph (bank cycleControl))) = some true := by
  have width := (EUThreeSAT.syntaxCheck_iff cycleControl).mp (by decide)
  have prior : Recovery.solveSource cycleControl = none := rfl
  have value : cycleControl.NAESatisfiable := ⟨fun x => x%2 == 0,by decide⟩
  have hitC : (onCompiled cycleCompiled).isSome = true :=
    compiled_total_at_anchor (p := 2) (by decide) cycle_anchor_hits
  have hit : (onCompiled (compile cycleControl)).isSome = true :=
    (congrArg (fun c => (onCompiled c).isSome) compile_cycle).trans hitC
  obtain ⟨b,solved⟩ := Option.isSome_iff_exists.mp (source_total_of_compiled hit)
  have truth := (solve_source_exact (f := cycleControl) (b := b) width solved).mpr value
  exact ⟨prior,(raw_image_replay width).trans (solved.trans (congrArg some truth))⟩

#print axioms binary_groups_erase_shared_reference
#print axioms bridge_controls_previous_declines
#print axioms raw_bridge_controls_opposite
#print axioms overlapping_cycle_decided_after_one_anchor

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.PhaseGroups
