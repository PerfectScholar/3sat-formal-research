import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationMergeChecks
import ResidualScopeGuardUnitCore

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 2200000
set_option maxRecDepth 25000
attribute [local irreducible] ForcedBatch.forced ProjectedPins.viable

private def realized : List Names := [[0,5],[1,5],[2,5],[0,3,5],[1,3,5],[2,3,5]]

private theorem realized_models : realized.all (checks (merged false)) = true := by decide +kernel

private theorem only_pin {l : Literal Nat} (used : l ∈ learn (merged false)) : l = (5,true) := by
  have named := Closure.learned_names (mid_ready false) used
  have bounds : (Closure.names (merged false)).all (fun v => Decidable.decide (v < 6 ∧ v ≠ 4)) = true := by
    decide +kernel
  have inScope := of_decide_eq_true (List.all_eq_true.mp bounds _ named)
  have atFive : l.1 = 5 := by
    by_contra notFive
    have varied : ∀ (v : Fin 6) (bit : Bool), v.val ≠ 4 → v.val ≠ 5 →
        realized.any (fun a => a.contains v.val == !bit) = true := by decide +kernel
    obtain ⟨a,ha,opposite⟩ := List.any_eq_true.mp (varied ⟨l.1,inScope.1⟩ l.2 inScope.2 notFive)
    have fixed := learns_only_fixed (model_of_check (List.all_eq_true.mp realized_models a ha)) used
    have clash : l.2 = !l.2 := fixed.symm.trans (beq_iff_eq.mp opposite)
    have differs (bit : Bool) : bit ≠ !bit := by cases bit <;> decide
    exact differs l.2 clash
  have valid : ([0,5] : Names) ∈ realized := by decide
  have fixed := learns_only_fixed (model_of_check (List.all_eq_true.mp realized_models _ valid)) used
  rw [atFive] at fixed
  exact Prod.ext atFive (fixed.symm.trans (by decide : ([0,5] : Names).contains 5 = true))

private theorem exterior_learns_none : ForcedBatch.forced exterior = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l hl
  have h : l ∈ learn (merged false) := List.mem_append_left _ hl
  have eq := only_pin h
  subst l
  have model : exterior.eval ([0] : Names).contains = true := by decide
  have clash := ForcedBatch.rejects_sound (ForcedBatch.mem_forced.mp hl).2 model
  change false = true at clash
  contradiction

private theorem report_learns_none {r : Report} (hr : r ∈ (merged false).2)
    (accepts : stamp r.1 ([0] : Names).contains ∈ r.2.2) : reportForced exterior r = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l hl
  have h : l ∈ learn (merged false) :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,hr,hl⟩)
  have eq := only_pin h
  have pinInReport : (5,true) ∈ reportForced exterior r := eq ▸ hl
  have base : exterior.eval ([0] : Names).contains = true := by decide
  have witness : Model (exterior,[r]) ([0] : Names).contains := by
    refine ⟨base,?_⟩
    intro t ht
    have same : t = r := List.mem_singleton.mp ht
    subst t
    exact accepts
  have learned : (5,true) ∈ learn (exterior,[r]) :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,List.mem_cons_self,pinInReport⟩)
  have clash := learns_only_fixed witness learned
  change false = true at clash
  contradiction

private theorem gate_unit {p : Pins} (hp : (5,true) ∈ p) :
    (5,true) ∈ ForcedBatch.forced (condition exterior p) := by
  have live : 5 ∈ (condition exterior p).distinctVars := by
    apply CNF.mem_distinctVars.mpr
    refine CNF.mem_vars.mpr ⟨[(0,true),(5,true)],List.mem_append_left _ (by decide),true,by decide⟩
  apply (GuardUnits.forced_exact (l := (5,true)) (condition_binary (root_ready false).1 p) live).mpr
  intro a h
  exact ((condition_exact ..).mp h).2 _ hp

private theorem gate_has_unit : (5,true) ∈ reportForced exterior (mergedGate false) := by
  let p : Pins := [(3,false),(3,false),(5,true)]
  let q : Pins := [(3,true),(3,true),(5,true)]
  have hp : (5,true) ∈ ForcedBatch.forced (condition exterior p) := gate_unit (by decide)
  have hq : (5,true) ∈ ForcedBatch.forced (condition exterior q) := gate_unit (by decide)
  change (5,true) ∈ common [ForcedBatch.forced (condition exterior p),ForcedBatch.forced (condition exterior q)]
  unfold common
  simp only [List.headD_cons]
  apply List.mem_filter.mpr
  refine ⟨hp,List.all_eq_true.mpr ?_⟩
  intro pins listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with found | found
  · rw [found]
    exact List.contains_iff_mem.mpr hp
  · rw [found]
    exact List.contains_iff_mem.mpr hq

private theorem signed_names_nodup {ns : Names} (unique : ns.Nodup) :
    (ConsequenceClosure.signedNames ns).Nodup := by
  induction ns with
  | nil => simp [ConsequenceClosure.signedNames]
  | cons v vs ih =>
    have parts := List.nodup_cons.mp unique
    change ([(v,false),(v,true)] ++ ConsequenceClosure.signedNames vs).Nodup
    apply List.nodup_append.mpr
    refine ⟨by simp,ih parts.2,?_⟩
    intro a ha l hl eq
    have aa : a.1 = v := by
      rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using ha :
          a = (v,false) ∨ a = (v,true)) with rfl | rfl <;> rfl
    have name := ConsequenceClosure.signedNames_mem.mp hl
    exact parts.1 (((congrArg Prod.fst eq).symm.trans aa) ▸ name)

private theorem gate_units_unique : (reportForced exterior (mergedGate false)).Nodup := by
  let p : Pins := [(3,false),(3,false),(5,true)]
  let q : Pins := [(3,true),(3,true),(5,true)]
  have first : (ForcedBatch.forced (condition exterior p)).Nodup := by
    rw [ForcedBatch.forced]
    exact List.Nodup.filter _ (signed_names_nodup (CNF.nodup_distinctVars _))
  change ((ForcedBatch.forced (condition exterior p)).filter (fun l =>
    [ForcedBatch.forced (condition exterior p),ForcedBatch.forced (condition exterior q)].all
      (fun pins => pins.contains l))).Nodup
  exact first.filter _

theorem units_literal : learn (merged false) = [(5,true)] := by
  have quietPair : reportForced exterior mergedPair = [] :=
    report_learns_none (by simp [merged]) (by decide)
  have quietOne : reportForced exterior one = [] :=
    report_learns_none (by simp [merged]) (by decide)
  have reduced : learn (merged false) = reportForced exterior (mergedGate false) := by
    simp [learn,merged,exterior_learns_none,quietPair,quietOne]
  have only (l : Literal Nat) (hl : l ∈ reportForced exterior (mergedGate false)) : l = (5,true) := by
    apply only_pin
    rw [reduced]
    exact hl
  rw [reduced]
  cases h : reportForced exterior (mergedGate false) with
  | nil =>
    have carried := gate_has_unit
    simp [h] at carried
  | cons first rest =>
    have exactFirst := only first (h.symm ▸ List.mem_cons_self)
    subst first
    have listUnique := gate_units_unique
    rw [h] at listUnique
    have unique := List.nodup_cons.mp listUnique
    have empty : rest = [] := List.eq_nil_iff_forall_not_mem.mpr (fun l hl =>
      unique.1 (only l (h.symm ▸ List.mem_cons_of_mem _ hl) ▸ hl))
    rw [empty]

theorem reawakened : learn (merged false) ≠ [] := by
  rw [units_literal]
  exact List.cons_ne_nil _ _

theorem next_resolves : compact (merged false) = resolved := by
  have fixed : restrict (merged false) [(5,true)] = resolved := by
    apply beq_iff_eq.mp
    decide +kernel
  have safe : FloodClosure.collision ([(5,true)] : Pins) = false := by decide
  simpa [compact,units_literal,safe] using fixed

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

