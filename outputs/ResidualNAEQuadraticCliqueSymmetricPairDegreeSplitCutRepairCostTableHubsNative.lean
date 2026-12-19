import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairCostTableNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairCostTableHubs

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2600000
set_option maxRecDepth 15700
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev A := encPair N N
private abbrev Ls := encCutChoices
abbrev encHubInput := encPair (encPair N N) encCutChoices
private abbrev H := encHubInput

def hubFreeDemand (q : HubInput) : Nat := (q.2.map Prod.fst).sum

theorem hub_choice_limit (right : Bool) (q : HubInput) :
    demandLimit (q.2.map (hubChoice right)) = hubFreeDemand q := by
  simp only [demandLimit,hubFreeDemand,List.map_map,Function.comp_def,hubChoice]

def tryHubViolation (budget : Nat) (q : HubInput) : Option Bool :=
  if hubFreeDemand q ≤ budget then some (weightedHubViolation q) else none

theorem try_hub_violation_exact (budget : Nat) (q : HubInput) :
    tryHubViolation budget q = some true ↔
      hubFreeDemand q ≤ budget ∧ ∃ s : Nat → Bool, violates (weightedHub q) s := by
  by_cases allowed : hubFreeDemand q ≤ budget
  · simp [tryHubViolation,allowed,weighted_hub_violation_exact]
  · simp [tryHubViolation,allowed]

theorem try_hub_violation_none (budget : Nat) (q : HubInput) :
    tryHubViolation budget q = none ↔ budget < hubFreeDemand q := by
  by_cases allowed : hubFreeDemand q ≤ budget
  · simp [tryHubViolation,allowed,Nat.not_lt.mpr allowed]
  · simp [tryHubViolation,allowed,Nat.lt_of_not_ge allowed]

private theorem hub_free_demand_poly : ComputableInPolyTime hubFreeDemand H N :=
  binary_sum.comp ((map (fst N A)).comp (snd A Ls))

theorem hub_total_poly : ComputableInPolyTime hubTotal H N :=
  binary_add' (binary_add' (fst A Ls).fst' (fst A Ls).snd') hub_free_demand_poly

theorem hub_choices_poly (right : Bool) :
    ComputableInPolyTime (fun q : HubInput => q.2.map (hubChoice right)) H Ls := by
  have keep := fst N A
  have left := (snd N A).fst'
  have rightWire := (snd N A).snd'
  have both := binary_add' left rightWire
  have inactive : ComputableInPolyTime (hubChoice false) encCutChoice encCutChoice :=
    keep.prod ((const 0).prod both)
  have active : ComputableInPolyTime (hubChoice true) encCutChoice encCutChoice :=
    (keep.prod (rightWire.prod left)).of_enc_eq (fun p => by simp [hubChoice])
  cases right
  · exact (map inactive).comp (snd A Ls)
  · exact (map active).comp (snd A Ls)

theorem hub_offset_poly (right : Bool) :
    ComputableInPolyTime (hubOffset right) H N := by
  cases right
  · exact const 0
  · exact (fst A Ls).snd'

private def clippedHubPhase (right : Bool) (p : Nat × HubInput) : Bool :=
  let q := p.2
  let ps := q.2.map (hubChoice right)
  hasCheapSplit (hubTotal q) (hubOffset right q) 0 (buildCosts (min (hubFreeDemand q) p.1) ps)

private theorem clipped_hub_phase_exact {p : Nat × HubInput} (fits : hubFreeDemand p.2 ≤ p.1) (right : Bool) :
    clippedHubPhase right p = testHubPhase right p.2 := by
  simp only [clippedHubPhase,testHubPhase,Nat.min_eq_left fits,hub_choice_limit]

private theorem clipped_hub_phase_poly (right : Bool) :
    ComputableInPolyTime (clippedHubPhase right) (encPair U H) B := by
  let cap := fst U H
  let q := snd U H
  let free := hub_free_demand_poly.comp q
  let count := binary_to_unary_bounded (binary_min' free (unary_to_binary.comp cap)) cap
    (fun p => Nat.min_le_right _ p.1)
  let rows := (hub_choices_poly right).comp q
  let table := build_costs_poly.comp (count.prod rows)
  let margin := (hub_total_poly.comp q).prod (((hub_offset_poly right).comp q).prod (const (encOut := N) 0))
  exact has_cheap_split_poly.comp (margin.prod table)

theorem try_hub_violation_poly :
    ComputableInPolyTime (fun p : Nat × HubInput => tryHubViolation p.1 p.2) (encPair U H) (encOption B) := by
  let cap := unary_to_binary.comp (fst U H)
  let free := hub_free_demand_poly.comp (snd U H)
  let run := (optionSome B).comp (bool_or' (clipped_hub_phase_poly false) (clipped_hub_phase_poly true))
  refine ((binary_le' free cap).ite run (const none)).of_enc_eq (fun p => ?_)
  by_cases fits : hubFreeDemand p.2 ≤ p.1
  · simp [tryHubViolation,weightedHubViolation,fits,clipped_hub_phase_exact fits]
  · simp [tryHubViolation,fits]

def tryLinearHubViolation (perLeaf : Nat) (q : HubInput) : Option Bool :=
  tryHubViolation (q.2.length*perLeaf) q

theorem try_linear_hub_violation_poly (perLeaf : Nat) :
    ComputableInPolyTime (tryLinearHubViolation perLeaf) H (encOption B) := by
  let size := (length_list encCutChoice).comp (snd A Ls)
  let bound := unary_mul' size (const perLeaf)
  exact try_hub_violation_poly.comp (bound.prod (id' (encIn := H)))

theorem try_linear_hub_total_on_bounded_rows {perLeaf : Nat} {q : HubInput}
    (loads : ∀ p ∈ q.2, p.1 ≤ perLeaf) :
    tryLinearHubViolation perLeaf q = some (weightedHubViolation q) := by
  have raw : (q.2.map Prod.fst).sum ≤ (q.2.map fun _ => perLeaf).sum :=
    List.sum_le_sum loads
  have fits : hubFreeDemand q ≤ q.2.length*perLeaf := by
    simpa only [hubFreeDemand,List.map_const',List.sum_replicate,Nat.nsmul_eq_mul] using raw
  simp [tryLinearHubViolation,tryHubViolation,fits]

theorem try_linear_hub_controls :
    tryLinearHubViolation 4 ((3,3),[(2,(2,2)),(2,(2,2))]) = some true ∧
    tryLinearHubViolation 4 ((4,4),[(2,(2,2)),(4,(4,4))]) = some false ∧
    tryLinearHubViolation 4 ((3,3),[(16,(2,2)),(16,(2,2))]) = none ∧
    tryLinearHubViolation 1 ((2^100,2^100),[(1,(2^99,2^99))]) = some true := by decide

#print axioms try_hub_violation_exact
#print axioms try_hub_violation_none
#print axioms try_hub_violation_poly
#print axioms try_linear_hub_violation_poly
#print axioms try_linear_hub_total_on_bounded_rows
#print axioms try_linear_hub_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
