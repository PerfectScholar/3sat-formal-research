import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimWireSeed
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutRaceLinked

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.WireSeed

open SignedSharing (Triple rowHolds)
open Cslib.Logic.PL

set_option maxHeartbeats 1450000
set_option maxRecDepth 2000
attribute [local irreducible] keep Separator.PatternGuard.viable

def hidden (rotate : Bool) : Query :=
  ([(2,3,4), if rotate then (4,2,3) else (3,2,4), (6,7,8), (7,6,8),
    (0,2,3), (1,6,7), (5,2,6)],0,1)

def joinRow : Triple := (5,2,6)

private def obstruction (v : Nat) : Bool := v == 0 || v == 3 || v == 5

theorem hidden_same_support :
    (hidden false).1.map (fun t => (Pivot.rowNames t).toFinset) =
      (hidden true).1.map (fun t => (Pivot.rowNames t).toFinset) := by decide

theorem hidden_same_seed : seed (hidden false) = seed (hidden true) := by decide

private theorem legacy_seed_allows :
    (seed (hidden false)).eval obstruction = true := by decide

private theorem right_seed_allows :
    (seed (enrich (hidden true))).eval obstruction = true := by decide

private theorem obstructs_row : ¬ rowHolds joinRow obstruction := by
  change ¬ (obstruction 5 = obstruction 2 ∨ obstruction 5 = obstruction 6)
  decide

private theorem row_is_wide : Separator.GroundRows.rowReport (0,1) joinRow = none := by decide

theorem old_keeps_join (rotate : Bool) : joinRow ∈ (trim (hidden rotate)).1 := by
  apply List.mem_filter.mpr
  refine ⟨by cases rotate <;> decide,?_⟩
  change keep (0,1) (seed (hidden rotate)) joinRow = true
  rw [keep,row_is_wide]
  apply (canFail_exact (seed_width (hidden rotate)) _).mpr
  refine ⟨obstruction,?_,obstructs_row⟩
  cases rotate with
  | false => exact legacy_seed_allows
  | true => rw [← hidden_same_seed]; exact legacy_seed_allows

private theorem forces_pins_on_join {a : Nat → Bool} (works : (seed (enrich (hidden false))).eval a = true) :
    a 2 = true ∧ a 6 = false := by
  have firstEdge : (2,3) ∈ Wires.wires (hidden false).1 := by decide
  have secondEdge : (6,7) ∈ Wires.wires (hidden false).1 := by decide
  have agrees := seed_respects_wires works
  have eq23 : a 2 = a 3 := agrees _ firstEdge
  have eq67 : a 6 = a 7 := agrees _ secondEdge
  obtain ⟨hi,lo,narrow⟩ := seed_reads works
  have firstRow : (0,2,3) ∈ (enrich (hidden false)).1 :=
    List.mem_append_left _ (show (0,2,3) ∈ (hidden false).1 by decide)
  have secondRow : (1,6,7) ∈ (enrich (hidden false)).1 :=
    List.mem_append_left _ (show (1,6,7) ∈ (hidden false).1 by decide)
  have firstCNF : Separator.GroundRows.rowReport (0,1) (0,2,3) = some [[(2,true),(3,true)]] := by decide
  have secondCNF : Separator.GroundRows.rowReport (0,1) (1,6,7) = some [[(6,false),(7,false)]] := by decide
  have first := narrow _ firstRow _ firstCNF
  have second := narrow _ secondRow _ secondCNF
  change a 0 = true at hi
  change a 1 = false at lo
  change a 0 = a 2 ∨ a 0 = a 3 at first
  change a 1 = a 6 ∨ a 1 = a 7 at second
  rw [← eq23,or_self,hi] at first
  rw [← eq67,or_self,lo] at second
  exact ⟨first.symm,second.symm⟩

theorem promoted_wires_remove_join : joinRow ∉ (trim (enrich (hidden false))).1 := by
  intro inTrim
  change joinRow ∈ (enrich (hidden false)).1.filter (keep (0,1) (seed (enrich (hidden false)))) at inTrim
  have used : keep (0,1) (seed (enrich (hidden false))) joinRow = true := (List.mem_filter.mp inTrim).2
  rw [keep,row_is_wide] at used
  obtain ⟨a,seedOk,fails⟩ := (canFail_exact (seed_width (enrich (hidden false))) _).mp used
  obtain ⟨one,zero⟩ := forces_pins_on_join seedOk
  have distinct : a 2 ≠ a 6 := fun eq => Bool.noConfusion (one.symm.trans (eq.trans zero))
  exact fails (Race.row_true_of_opposite distinct)

theorem recentered_keeps_join : joinRow ∈ (trim (enrich (hidden true))).1 := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_append_left _ (by decide : joinRow ∈ (hidden true).1),?_⟩
  change keep (0,1) (seed (enrich (hidden true))) joinRow = true
  rw [keep,row_is_wide]
  exact (canFail_exact (seed_width (enrich (hidden true))) _).mpr
    ⟨obstruction,right_seed_allows,obstructs_row⟩

theorem hidden_inputs_satisfiable (rotate : Bool) : Pinned (hidden rotate) := by
  let a (v : Nat) := v < 5 && v != 1
  refine ⟨a,?_,rfl,rfl⟩
  intro t used
  cases rotate <;>
    (simp only [hidden,Bool.false_eq_true,ite_false,ite_true,List.mem_cons,List.not_mem_nil,or_false] at used;
     rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact .inl rfl | exact .inr rfl)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.WireSeed
