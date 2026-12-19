import ResidualCoveredPivotLinearImage
import ResidualChainResourceTicketCoveredProjection

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.CoveredLinear

open Cslib.Logic.PL Finset
open HornPair (LinearThree)
open SignedPropagationSubstitution (Substitution)
open SilentPivot (mappedRow)
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock

set_option maxHeartbeats 780000

private def lifted (cap : Nat) (f : CNF Nat) : Substitution Nat :=
  fun v => sourceMap (Barrier.pad cap f) (v+(cap+3))

attribute [local irreducible] sourceMap prepare

private theorem payload_image (cap : Nat) (f : CNF Nat) :
    AutarkyRecovery.payload cap f = CoveredPivot.Linear.image (lifted cap f) f := by
  change (((f.relabel (fun n => n+(cap+3))).map (residualRow (Barrier.pad cap f)))).dedup = _
  simp only [CoveredPivot.Linear.image,CNF.relabel,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [residualRow,mappedRow,Clause.relabel,← List.map_reverse,List.map_map,Function.comp_def]
  rfl

private theorem lifted_inj {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    CoveredPivot.Linear.LiveInjective (lifted cap f) f := by
  intro x y hx hy same
  have shift {v : Nat} (used : v ∈ f.vars) : v+(cap+3) ∈ (Barrier.pad cap f).vars := by
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
    refine CNF.mem_vars.mpr ⟨r.relabel (fun n => n+(cap+3)),List.mem_append_right _ (List.mem_map_of_mem hr),b,?_⟩
    exact List.mem_map.mpr ⟨(v,b),hl,rfl⟩
  have eq := source_rep_injective (Barrier.pad_width cap shape) (shift hx) (shift hy) same
  omega

theorem payload_linear {cap : Nat} {f : CNF Nat} (shape : LinearThree f) : LinearThree (AutarkyRecovery.payload cap f) := by
  rw [payload_image]
  exact CoveredPivot.Linear.image_linear shape (lifted_inj (CoveredPivot.Linear.exact_three shape))

theorem payload_both {cap : Nat} {f : CNF Nat} (both : PureSweep.BothSigns f) : PureSweep.BothSigns (AutarkyRecovery.payload cap f) := by
  rw [payload_image]
  exact CoveredPivot.Linear.image_both both

theorem payload_count {cap : Nat} {f : CNF Nat} (shape : LinearThree f) :
    (AutarkyRecovery.payload cap f).distinctVars.length = f.distinctVars.length := by
  rw [payload_image]
  exact CoveredPivot.Linear.image_name_count (lifted_inj (CoveredPivot.Linear.exact_three shape))

theorem payload_nonhorn {cap : Nat} {f : CNF Nat} (bad : ¬ Orientation.Renamable f) :
    ¬ Orientation.Renamable (AutarkyRecovery.payload cap f) := by
  rw [payload_image]
  exact fun model => bad (CoveredPivot.Linear.image_horn_reflects model)

theorem payload_image_witness (cap : Nat) {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    ∃ s : Substitution Nat,CoveredPivot.Linear.LiveInjective s f ∧ AutarkyRecovery.payload cap f = CoveredPivot.Linear.image s f :=
  ⟨lifted cap f,lifted_inj shape,payload_image cap f⟩

theorem covered_recovers_exactly {cap : Nat} {f : CNF Nat} (shape : LinearThree f) (both : PureSweep.BothSigns f) :
    CoveredProjection.reduce (Barrier.raw cap f) = AutarkyRecovery.payload cap f := by
  let hub := (sourceMap (Barrier.pad cap f) 0).1
  have exactWidth := CoveredPivot.Linear.exact_three shape
  have run : CoveredPivot.Run (prepare (Barrier.raw cap f)) (AutarkyRecovery.payload cap f) := by
    rw [← AutarkyRecovery.erase_hub_eq_payload exactWidth]
    refine .next .initial [hub] ?_
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact CoveredPivot.silent_safe (PivotProjection.padded_hub_safe exactWidth)
  exact (CoveredPivot.stable_terminal_unique run
    (CoveredPivot.Linear.candidates_empty (payload_linear shape) (payload_both both))).symm

theorem reciprocal_recovers_exactly {cap : Nat} {f : CNF Nat} (shape : LinearThree f) (both : PureSweep.BothSigns f) :
    AutarkyRecovery.reduce (Barrier.raw cap f) = AutarkyRecovery.payload cap f := by
  have stable := (ReciprocalAutarky.step_eq_iff _).mpr
    (CoveredPivot.Linear.reciprocal_empty (payload_linear (cap := cap) shape) (payload_both both))
  rw [AutarkyRecovery.reduce,AutarkyRecovery.closure_recovers_payload (CoveredPivot.Linear.exact_three shape)]
  exact Function.iterate_fixed stable _

private theorem support_le {g f : CNF Nat} (incl : g ⊆ f) : g.distinctVars.length ≤ f.distinctVars.length := by
  have members : g.distinctVars.toFinset ⊆ f.distinctVars.toFinset := by
    intro v hv
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hv))
    exact List.mem_toFinset.mpr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,incl hr,b,hl⟩))
  have bound := Finset.card_le_card members
  rwa [List.toFinset_card_of_nodup (CNF.nodup_distinctVars g),List.toFinset_card_of_nodup (CNF.nodup_distinctVars f)] at bound

private theorem horn_restrict {g f : CNF Nat} (incl : g ⊆ f) : Orientation.Renamable f → Orientation.Renamable g := by
  rintro ⟨mask,oriented⟩
  refine ⟨mask,?_⟩
  intro r hr
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp hr
  exact oriented _ (List.mem_map_of_mem (incl used))

attribute [local irreducible] Orientation.decideHorn in
theorem terminal_stalls {cap : Nat} {g f : CNF Nat} (incl : g ⊆ f)
    (over : cap < g.distinctVars.length) (bad : ¬ Orientation.Renamable g) : terminal cap f = none := by
  have tooWide := Nat.not_le_of_gt (over.trans_le (support_le incl))
  have no : ¬ Orientation.Renamable f := fun h => bad (horn_restrict incl h)
  have absent : Orientation.decideHorn f = none := by
    cases h : Orientation.decideHorn f with
    | none => rfl
    | some value => exact (no ((Orientation.decideHorn_spec _ value).mp h).1).elim
  simp [terminal,tooWide,absent]

attribute [local irreducible] AutarkyRecovery.reduce PivotProjection.reduce CoveredProjection.reduce in
theorem all_inspections_decline {cap : Nat} {f : CNF Nat} (shape : LinearThree f) (both : PureSweep.BothSigns f)
    (over : cap < f.distinctVars.length) (bad : ¬ Orientation.Renamable f) :
    Barrier.declineCheck cap (Barrier.raw cap f) = true ∧ AutarkyRecovery.inspect cap (Barrier.raw cap f) = none ∧
      PivotProjection.inspect cap (Barrier.raw cap f) = none ∧ CoveredProjection.inspect cap (Barrier.raw cap f) = none := by
  have bound : cap < (AutarkyRecovery.payload cap f).distinctVars.length := by rwa [payload_count shape]
  have obstruction := payload_nonhorn (cap := cap) bad
  have dropped : terminal cap (AutarkyRecovery.payload cap f) = none := terminal_stalls (fun _ h => h) bound obstruction
  have incl : AutarkyRecovery.payload cap f ⊆ PivotProjection.reduce (Barrier.raw cap f) := by
    rw [← covered_recovers_exactly shape both]
    exact (CoveredProjection.reduce_sublist _).subset
  have older := terminal_stalls incl bound obstruction
  exact ⟨Barrier.raw_declines cap (CoveredPivot.Linear.exact_three shape),
    by simp [AutarkyRecovery.inspect,reciprocal_recovers_exactly shape both,dropped],
    by simp [PivotProjection.inspect,older],
    by simp [CoveredProjection.inspect,covered_recovers_exactly shape both,dropped]⟩

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.CoveredLinear
