import ResidualPositiveWitnessCoveringEntry
import ResidualClosedComponentSaturationEntryExample
import ResidualPositiveWitnessCoverageLayout

/-! At cap zero the signed incidence of the covering quotient gives a new decision. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Witnesses

open Cslib.Logic.PL
open OccurrenceComponentCount (image normalize)
open TriangleBarrier (balancedAnchor anchor_shape)
open ClosedComponentSqueeze.Saturation (result)
open ClosedComponentSqueeze (small small_exact trim trimWith)
open PhaseJoin.Cofactor
open TwoTerminal.SignedIncidence.PositiveWitness (target_removed project_sat)
open TwoTerminal.SignedIncidence.PositiveWitness.Layout (projected_row_image)

set_option maxRecDepth 3000
set_option maxHeartbeats 2000000

private def quotient : CNF Nat := SharedPhases.refineRows (table (image balancedAnchor))

private theorem anchor_core : SharedPhases.refineRows (table (image balancedAnchor)) = quotient := rfl

private theorem normalize_zero_of_no_units {f : CNF Nat} (noUnit : ∀ r ∈ f,r.length ≠ 1) :
    ClosedComponentSqueeze.normalize 0 f = f := by
  have smallEmpty : small 0 f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b used
    obtain ⟨first,bound⟩ := small_exact.mp used
    have nil : b = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
    have chart := TwoTerminal.SignedIncidence.Components.discover_mem.mp first
    obtain ⟨v,active,placed⟩ := Blocks.block_cases chart
    have inside : v ∈ b := placed ▸ TwoTerminal.SignedIncidence.Components.seed_hit active
    exact List.not_mem_nil (nil ▸ inside)
  have trimSame : trim 0 f = f := by
    rw [trim,smallEmpty,trimWith]
    change TwoTerminal.outsideRows f [] = f
    apply List.filter_eq_self.mpr
    intro r _
    have never : TwoTerminal.touches [] r = false := Bool.eq_false_iff.mpr (fun hit => by
      obtain ⟨_,_,away⟩ := (TwoTerminal.touches_iff [] r).mp hit
      exact List.not_mem_nil away)
    simp only [never,Bool.not_false]
  have noOffer (ends : TwoTerminal.Ends) : (SemanticSupport.ForcedFlood.offer 0 f ends).2 = [] := by
    unfold SemanticSupport.ForcedFlood.offer SemanticSupport.ForcedFlood.profile
    split
    · rename_i valid
      obtain ⟨nonempty,_,bounded,_⟩ := (SemanticSupport.NeutralFlood.layout_iff ..).mp valid
      exact (nonempty (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bounded))).elim
    · rfl
  have learnsNone : SemanticSupport.ForcedFlood.Detach.learned 0 f = [] := by
    simp [SemanticSupport.ForcedFlood.Detach.learned,SemanticSupport.ForcedFlood.guards,
      SemanticSupport.ForcedFlood.plans,List.flatMap_map,noOffer]
  have none := CNF.findUnit?_eq_none_iff.mpr noUnit
  have propagateSame : f.unitPropagate = f := by
    unfold CNF.unitPropagate CNF.unitPropagateWithTrail
    cases h : f.length <;> simp [CNF.unitPropagateWithTrailAux,none]
  rw [ClosedComponentSqueeze.normalize,trimSame,SemanticSupport.ForcedFlood.Detach.squeeze,
    learnsNone,List.append_nil,propagateSame,trimSame]

private theorem anchor_rows3 : ∀ r ∈ normalize balancedAnchor,r.length = 3 :=
  OccurrenceComponentCount.normalize_three (fun r used => (anchor_shape.1.1.1 r used).1.le)

private theorem anchor_raw : quotient = rawQuotient (normalize balancedAnchor) :=
  raw_refined_layout_of_both anchor_shape.1.1 TriangleBarrier.anchor_both

attribute [local irreducible] quotient

private theorem quotient_ternary : ∀ r ∈ quotient,r.length = 3 := by
  rw [anchor_raw]
  exact fun r used => (linear_quotient_shape anchor_shape.1.1 r used).1

private theorem normalize_replay : ClosedComponentSqueeze.normalize 0 quotient = quotient :=
  normalize_zero_of_no_units (fun r used => by simp [quotient_ternary r used])

local notation "projectMarked" => TwoTerminal.SignedIncidence.PositiveWitness.project
local notation "marked" => TwoTerminal.SignedIncidence.PositiveWitness.targets

private theorem projection_literal_origin {f : CNF Nat} {r : Clause Nat} (row : r ∈ projectMarked f)
    {l : Literal Nat} (hit : l ∈ r) : l.1 ∈ f.vars := by
  change r ∈ TwoTerminal.SignedIncidence.Components.compileWith (f,marked f) at row
  rcases List.mem_append.mp row with header | block
  · exact CNF.mem_vars.mpr ⟨r,(TwoTerminal.mem_outside.mp header).1,l.2,hit⟩
  · obtain ⟨p,_,localRow⟩ := List.mem_flatMap.mp block
    unfold TwoTerminal.SignedIncidence.Component.project at localRow
    split at localRow
    · exact (List.not_mem_nil localRow).elim
    · obtain rfl := List.mem_singleton.mp localRow
      obtain ⟨q,hq,hl⟩ := List.mem_flatten.mp ((List.mem_filter.mp (List.mem_dedup.mp hit)).1)
      exact CNF.mem_vars.mpr ⟨q,(TwoTerminal.mem_local.mp hq).1,l.2,hl⟩

private theorem anchor_projection_empty : projectMarked balancedAnchor = [] := by
  have checked : balancedAnchor.vars.all (marked balancedAnchor).contains = true := by decide
  have all (v : Nat) (live : v ∈ balancedAnchor.vars) : v ∈ marked balancedAnchor :=
    List.contains_iff_mem.mp (List.all_eq_true.mp checked v live)
  obtain ⟨a,model⟩ := (project_sat balancedAnchor).mpr ⟨_,TriangleBarrier.anchor_model⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  obtain ⟨l,hit,_⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r used)
  exact target_removed (all _ (projection_literal_origin used hit))
    (CNF.mem_vars.mpr ⟨r,used,l.2,hit⟩)

private theorem projected_replay : projected quotient = [] := by
  have layout := refined_counted_layout_of_both anchor_shape.1.1 TriangleBarrier.anchor_both
  rw [anchor_core] at layout
  have inj := extended_parent_injective anchor_rows3
  have noCopies : (balancedAnchor.map List.toFinset).Nodup := by decide
  have checked : (quotient.map (fun r => (r.map
      (TwoTerminal.SignedIncidence.PositiveWitness.Layout.rename (extendedParent (normalize balancedAnchor)))).toFinset)).Perm
      (balancedAnchor.map List.toFinset) := layout
  have unique := List.Nodup.of_map _ (checked.nodup_iff.mpr noCopies)
  have both : PureSweep.BothSigns quotient := by
    rw [anchor_raw]
    exact quotient_both anchor_rows3 ((linear_source_recovers anchor_shape.1.1).symm ▸ TriangleBarrier.anchor_both)
  rw [projected,List.dedup_eq_self.mpr unique,PureSweep.prepare_of_both both]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  obtain ⟨q,hq,_⟩ := projected_row_image inj layout used
  exact List.not_mem_nil (anchor_projection_empty ▸ hq)

local notation "settleStep" => ClosedComponentSqueeze.Saturation.advance

private theorem fixed_of_normalize {cap : Nat} {f : CNF Nat}
    (same : ClosedComponentSqueeze.normalize cap f = f) (hasRows : Probe.emptyRow f = false) :
    result cap f = f := by
  have first : settleStep cap (f,false) = (f,true) := by
    simp [ClosedComponentSqueeze.Saturation.advance,ClosedComponentSqueeze.Saturation.finish,same,hasRows]
  have rest (k : Nat) : (settleStep cap)^[k] (f,true) = (f,true) := by
    induction k with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl
  rw [result,Function.iterate_succ_apply,first,rest]

private theorem covering_comparison {cap : Nat} {q : SignQuery} {f : CNF Nat}
    (passed : gate q (table q) = true) (preparedCore : SharedPhases.refineRows (table q) = f)
    (badFallback : TightClosure.run q = none) (priorRun : BatchSaturation.run q = none)
    (normalized : ClosedComponentSqueeze.normalize cap f = f)
    (noEmpty : Probe.emptyRow f = false) (projection : projected f = []) :
    Repeated.run cap q = none ∧ run cap q = some true := by
  have early : BatchSaturation.decideCore f = none := by
    cases found : BatchSaturation.decideCore f with
    | none => rfl
    | some answer =>
      have branch : BatchSaturation.attempt q = some answer := by
        rw [BatchSaturation.attempt,ite_eq_left passed,preparedCore,found]
      rw [BatchSaturation.run,branch] at priorRun
      change some answer = none at priorRun
      cases priorRun
  have one : finish f = none := by simp [finish,noEmpty,early]
  have afterOne : finish (ClosedComponentSqueeze.normalize cap f) = none := by rw [normalized,one]
  have fixed : result cap (ClosedComponentSqueeze.normalize cap f) = f := by
    rw [normalized,fixed_of_normalize normalized noEmpty]
  have late : finish (result cap (ClosedComponentSqueeze.normalize cap f)) = none := by rw [fixed,one]
  have repeated : Repeated.decideCore cap f = none :=
    (Repeated.decide_core_uses_fixed_point early afterOne).trans late
  have next : decideCore cap f = some true := by
    rw [decide_core_projects_fixed early afterOne late,fixed,projection]; rfl
  have oldAttempt : Repeated.attempt cap q = none := by
    rw [Repeated.attempt,ite_eq_left passed,preparedCore,repeated]
  have newAttempt : attempt cap q = some true := by
    rw [attempt,ite_eq_left passed,preparedCore,next]
  refine ⟨?_,?_⟩
  · unfold Repeated.run
    rw [oldAttempt]; exact badFallback
  · unfold run
    rw [newAttempt]; rfl

theorem anchor_projection_changes_covering_decision :
    Repeated.run 0 (image balancedAnchor) = none ∧ run 0 (image balancedAnchor) = some true := by
  have noEmpty : Probe.emptyRow quotient = false := Bool.eq_false_iff.mpr (fun hit => by
    have empty := quotient_ternary [] ((Probe.emptyRow_iff _).mp hit)
    contradiction)
  exact covering_comparison (raw_gate anchor_rows3) anchor_core
    (OccurrenceComponentCount.image_fixed (fun r used => (anchor_shape.1.1.1 r used).1.le))
    anchor_covering_comparison.1 normalize_replay noEmpty projected_replay

theorem retains_covering_controls :
    run 9 (image balancedAnchor) = some true ∧
      run 9 (cubeQuery false) = some true ∧ run 9 (cubeQuery true) = some false := by
  obtain ⟨anchor,yes,no⟩ := Repeated.inherited_covering_results
  exact ⟨retains_run anchor,retains_run yes,retains_run no⟩

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Witnesses
