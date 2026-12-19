import ResidualPhaseChoiceHellyProductEntryProjection

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.Entry

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice Domain Model offer allowed)
open BinaryAffine (Lit)
open CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange
open ChoicePair.TernaryDenial.JointClosure.Absorption.Factored

set_option maxHeartbeats 750000
set_option maxRecDepth 4500
attribute [local irreducible] initial ChoicePair.start DemandRadius.names DemandRadius.rows
  DemandRadius.residualReply BinaryAffine.summary BinaryAffine.blocked

private def selected (f : CNF Nat) (i : Nat) : Lit :=
  if i = 0 then (0,true) else if i < 4 then (0,false) else (f.vars.dedup.getD (i-4) 0,false)

private theorem selected_live {f : CNF Nat} {r : Domain} (hr : r ∈ rows f) (first : 0 < f.length) :
    selected f r.2 ∈ r.1 := by
  rcases List.mem_cons.mp hr with rfl | later
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr first))
  rcases List.mem_append.mp later with anchor | outside
  · simp only [anchorRows,List.mem_cons,List.not_mem_nil,or_false] at anchor
    rcases anchor with rfl | rfl | rfl <;> simp [selected]
  · obtain ⟨⟨v,i⟩,listed,rfl⟩ := List.mem_map.mp outside
    have name : f.vars.dedup[i]? = some v := List.mk_mem_zipIdx_iff_getElem?.mp listed
    have high : ¬ i+4 < 4 := by omega
    simp [selected,variableRow,high,List.getD_eq_getElem?_getD,name]

private theorem selected_negative (f : CNF Nat) {i : Nat} (nz : i ≠ 0) : (selected f i).2 = false := by
  simp only [selected,ite_eq_right nz]
  split <;> rfl

private theorem padding_fits_negative (f : CNF Nat) (a : Choice) (polarity : a.2.2 = false) :
    fits (padded f) (0,true) a = true := by
  by_cases small : a.1 < 4
  · simp [fits,small]
  · have lit : a.2 = (a.2.1,false) := Prod.ext rfl polarity
    rw [fits,ite_eq_right small,show (padded f).getD 0 [] = [(0,true),(1,true)] from rfl,lit]
    simp

theorem padded_initial_model (f : CNF Nat) : Model (initial (padded f)) := by
  let g := padded f
  have live {r : Domain} (hr : r ∈ rows g) : selected g r.2 ∈ r.1 := selected_live hr (by simp [g,padded,padding])
  let lifted := fun i : Nat => (key (i,selected g i),true)
  refine ⟨lifted,?_,?_⟩
  · rw [initial_rows]
    intro r hr
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
    exact List.mem_map_of_mem (live hd)
  · rw [initial_rows]
    intro r hr s hs apart
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    let a := offer d (selected g d.2)
    let b := offer e (selected g e.2)
    change allowed (initial g).2 (liftOffer a) (liftOffer b) = true
    apply (allowed_initial (ChoicePair.offer_mem hd (live hd)) (ChoicePair.offer_mem he (live he))).mpr
    have different : a.1 ≠ b.1 := apart
    have admits : admitsEdge g (a,b) = true := by
      by_cases az : a.1 = 0
      · have bz : b.1 ≠ 0 := fun eq => different (az.trans eq.symm)
        have pick : a.2 = (0,true) := by change selected g a.1 = _; simp [selected,az]
        simpa only [admitsEdge,beq_iff_eq.mpr az,ite_true,pick] using
          padding_fits_negative f b (selected_negative g bz)
      · by_cases bz : b.1 = 0
        · have pick : b.2 = (0,true) := by change selected g b.1 = _; simp [selected,bz]
          simpa only [admitsEdge,beq_eq_false_iff_ne.mpr az,Bool.false_eq_true,ite_false,
            beq_iff_eq.mpr bz,ite_true,pick] using padding_fits_negative f a (selected_negative g az)
        · simpa [admitsEdge,az,bz] using bne_iff_ne.mpr different
    change rejects g a b = false
    simp only [rejects,admits,Bool.not_true,Bool.and_false]

private theorem base_live (f : CNF Nat) : (base f).Satisfiable :=
  ⟨fun _ => false,(base_eval f _).mpr ⟨rfl,by simp⟩⟩

theorem compiled_model (f : CNF Nat) : ChoiceLeaf.Models (base (padded f)) (compiled (padded f)) := by
  let g := padded f
  have scope : ChoiceLeaf.Scoped (DemandRadius.names (job g)) (compiled g) :=
    DemandRadius.rows_scoped (job g) (shared g)
  have thin : ∀ r ∈ base g, r.length ≤ 2 := fun _ => base_binary
  have comp := ChoicePair.start_exact (base := base g) (names := DemandRadius.names (job g)) thin (base_live g) scope
  have mod := padded_initial_model f
  simp only [initial,remaining_eq] at mod
  exact comp.mp mod

private theorem job_not_ready (f : CNF Nat) : (job f).1.all (DemandRadius.ready (shared f)) = false := by
  apply Bool.eq_false_iff.mpr
  intro all
  have member : demandRow (pivot f) ∈ (job f).1 := List.mem_map_of_mem List.mem_cons_self
  have yes := List.all_eq_true.mp all _ member
  rw [demand_not_ready] at yes
  contradiction

theorem previous_probe_declines (f : CNF Nat) : DemandRadius.probe (job (padded f)) = none := by
  let g := padded f
  have thin : ∀ r ∈ (job g).2, r.length ≤ 2 := fun _ => base_binary
  have check : ((job g).2.all fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (thin r hr))
  have accepts := job_not_ready g
  unfold DemandRadius.probe
  rw [ite_eq_left check]
  change DemandRadius.reply (job g) (shared g) = none
  unfold DemandRadius.reply
  cases result : DemandRadius.residualReply (job g) (shared g) with
  | none => rfl
  | some pass =>
    cases pass
    · simp [accepts]
    · exact (((DemandRadius.residual_reply_exact thin result).mp rfl) (compiled_model f)).elim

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

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.Entry
