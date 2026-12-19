import ResidualPhaseChoiceHellyProductDistinctEntry

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.DistinctEntry

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice Domain Model offer allowed)
open BinaryAffine (Lit)
open CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange
open ChoicePair.TernaryDenial.JointClosure.Absorption.Factored

set_option maxHeartbeats 780000
set_option maxRecDepth 4800
attribute [local irreducible] initial Entry.initial ChoicePair.start DemandRadius.names DemandRadius.rows DemandRadius.ready
  DemandRadius.residualReply BinaryAffine.summary BinaryAffine.blocked BinaryAffine.binaryCore

theorem lift_initial_model {f : CNF Nat} : Model (Entry.initial f) → Model (initial f) := by
  rintro ⟨w,select,fits⟩
  have picked (r : Domain) (hr : r ∈ rows f) : ∃ l ∈ r.1, (Entry.liftOffer (offer r l)).2 = w r.2 := by
    have live : Entry.liftDomain r ∈ (Entry.initial f).1 := by
      rw [Entry.initial_rows]
      exact List.mem_map_of_mem hr
    have raw := select (Entry.liftDomain r) live
    exact List.mem_map.mp raw
  refine ⟨fun i => aliasLit (w i) 0,?_,?_⟩
  · rw [initial_rows]
    intro r hr
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
    obtain ⟨l,hl,eq⟩ := picked d hd
    exact mem_alias_domain.mpr ⟨l,hl,0,by decide,congrArg (fun x => aliasLit x 0) eq⟩
  · rw [initial_rows]
    intro r hr s hs different
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    obtain ⟨a,ha,eq⟩ := picked d hd
    obtain ⟨b,hb,eq'⟩ := picked e he
    have rawL : Entry.liftDomain d ∈ (Entry.initial f).1 := by
      rw [Entry.initial_rows]
      exact List.mem_map_of_mem hd
    have rawR : Entry.liftDomain e ∈ (Entry.initial f).1 := by
      rw [Entry.initial_rows]
      exact List.mem_map_of_mem he
    have wire := fits (Entry.liftDomain d) rawL (Entry.liftDomain e) rawR different
    change allowed (Entry.initial f).2 (d.2,w d.2) (e.2,w e.2) = true at wire
    rw [← eq,← eq'] at wire
    have permit := (Entry.allowed_initial (ChoicePair.offer_mem hd ha) (ChoicePair.offer_mem he hb)).mp wire
    change allowed (initial f).2 (d.2,aliasLit (w d.2) 0) (e.2,aliasLit (w e.2) 0) = true
    rw [← eq,← eq']
    exact (allowed_initial (ChoicePair.offer_mem hd ha) (ChoicePair.offer_mem he hb) (by decide : 0 < 3) (by decide : 0 < 3)).mpr permit

theorem compiled_model (f : CNF Nat) : ChoiceLeaf.Models (base (padded f)) (compiled (padded f)) := by
  let g := padded f
  have scope : ChoiceLeaf.Scoped (DemandRadius.names (job g)) (compiled g) :=
    DemandRadius.rows_scoped (job g) (shared g)
  have thin : ∀ r ∈ base g, r.length ≤ 2 := fun _ => base_binary
  have comp := ChoicePair.start_exact (base := base g) (names := DemandRadius.names (job g)) thin (base_live g) scope
  have existsModel := lift_initial_model (Entry.padded_initial_model f)
  simp only [initial,remaining_eq] at existsModel
  exact comp.mp existsModel

private theorem job_not_ready (f : CNF Nat) : (job f).1.all (DemandRadius.ready (shared f)) = false := by
  apply Bool.eq_false_iff.mpr
  intro all
  have member : demand (pivot f) ∈ (job f).1 := List.mem_map_of_mem List.mem_cons_self
  have yes : DemandRadius.ready (shared f) (demand (pivot f)) = true := List.all_eq_true.mp all _ member
  have off := demand_not_ready (f := f) (r := pivot f) (List.mem_cons_self : pivot f ∈ rows f)
  exact Bool.false_ne_true (off.symm.trans yes)

theorem previous_probe_declines (f : CNF Nat) : DemandRadius.probe (job (padded f)) = none := by
  let g := padded f
  have thin : ∀ r ∈ (job g).2, r.length ≤ 2 := fun _ => base_binary
  have check : ((job g).2.all fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (thin r hr))
  unfold DemandRadius.probe
  rw [ite_eq_left check]
  change DemandRadius.reply (job g) (shared g) = none
  unfold DemandRadius.reply
  cases result : DemandRadius.residualReply (job g) (shared g) with
  | none => rfl
  | some pass =>
    cases pass
    · simp [job_not_ready g]
    · exact (((DemandRadius.residual_reply_exact thin result).mp rfl) (compiled_model f)).elim

theorem at_residual_call (f : CNF Nat) (solve : DemandRadius.Functional.ResidualSolver) :
    DemandRadius.Functional.applyResidual solve (job f) (shared f) = solve (shared f) (compiled f) := by
  unfold DemandRadius.Functional.applyResidual
  change solve (BinaryAffine.summary (base f ++ BinaryAffine.binaryCore (compiled f)) (DemandRadius.names (job f)))
    (ChoicePath.remaining (compiled f)) = _
  rw [binary_core_empty,List.append_nil,remaining_eq]
  rfl

theorem actual_probe_calls_residual (f : CNF Nat) (solve : DemandRadius.Functional.ResidualSolver) :
    DemandRadius.Functional.probeUsing solve (job (padded f)) =
      ((solve (shared (padded f)) (compiled (padded f))).elim none
        (DemandRadius.Functional.answer (job (padded f),shared (padded f)))) := by
  let g := padded f
  have check : ((job (padded f)).2.all fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun _ hr => decide_eq_true (base_binary hr))
  simp only [DemandRadius.Functional.probeUsing,previous_probe_declines f,Option.orElse_none,check,ite_true]
  change DemandRadius.Functional.replyUsing solve (job g,shared g) = _
  unfold DemandRadius.Functional.replyUsing
  rw [at_residual_call g]

theorem image_probe_declines_of_sound {solve : DemandRadius.Functional.ResidualSolver}
    (sound : DemandRadius.Functional.Correct solve) (f : CNF Nat) :
    DemandRadius.Functional.probeUsing solve (job (padded f)) = none := by
  let g := padded f
  have thin : ∀ r ∈ (job g).2, r.length ≤ 2 := fun _ => base_binary
  rw [actual_probe_calls_residual]
  change ((solve (shared g) (compiled g)).elim none (DemandRadius.Functional.answer (job g,shared g))) = none
  cases result : solve (shared g) (compiled g) with
  | none => rfl
  | some bit =>
    cases bit
    · simp [DemandRadius.Functional.answer,job_not_ready g]
    · have applied : DemandRadius.Functional.applyResidual solve (job g) (shared g) = some true :=
        (at_residual_call g solve).trans result
      exact (((DemandRadius.Functional.apply_residual_exact sound thin applied).mp rfl) (compiled_model f)).elim

theorem run_starts_on_image (f : CNF Nat) (solve : ChoicePair.State → Option Bool) :
    ShortTailEntry.runWith solve (shared f) (compiled f) = ShortTailEntry.followWith solve (initial f) := by
  have thin : ∀ r ∈ base f, r.length ≤ 2 := fun _ => base_binary
  have unblock : BinaryAffine.blocked (shared f) [] = false := by
    apply (ChoicePath.unblocked_iff (base := base f) thin (names := DemandRadius.names (job f)) (by simp)).mpr
    obtain ⟨u,yes⟩ := base_live f
    exact ⟨u,yes,by simp [BoundaryStates.Fits]⟩
  unfold ShortTailEntry.runWith
  simp only [unblock,Bool.false_eq_true,ite_false,initial,remaining_eq]

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.DistinctEntry
