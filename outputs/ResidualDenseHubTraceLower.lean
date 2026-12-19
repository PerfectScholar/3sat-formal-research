import ResidualDenseHubTraceEquivalence
import ResidualScopeGuardWitnessPropagationPrivateSplitJointComponentCutsWidthLower

/-! A sparse positive phase can require linearly growing split depth. -/
namespace CanonicalResidual.DenseHub

open Cslib.Logic.PL Finset DistinctSupports
open DenseCore (complete HasTwoRoots shift pairSign)
open SemanticSupport (Derivation ClauseInputs clauseFact)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

theorem trace_width {f : CNF Nat} {k : Nat} (proof : Probe.Trace k f) (width : RowBound f 3) :
    Derivation (ClauseInputs f) 2 (3+k) (clauseFact []) := by
  induction proof with
  | @empty k f found => exact row_input (fun r hr => (width r hr).trans (Nat.le_add_right 3 k)) [] found
  | @unit k f l found _ ih =>
    have wide : RowBound f (3+k) := fun r hr => (width r hr).trans (Nat.le_add_right 3 k)
    exact transfer_rows le_rfl (ih (restrict_bound width l.1 l.2))
      (unit_restrict_rows wide (row_input wide) found)
  | @split k f v _ _ ihNo ihYes =>
    have wide : RowBound f (3+k) := fun r hr => (width r hr).trans (Nat.le_add_right 3 k)
    exact combine_phases (guard_restrict wide v false (ihNo (restrict_bound width v false)))
      (guard_restrict wide v true (ihYes (restrict_bound width v true)))

theorem complete_width {f : CNF Nat} (width : RowBound f 3) : RowBound (complete f) 3 := by
  intro r hr
  rcases DenseCore.row_cases hr with old | ⟨u,_,v,_,_,rfl⟩
  · rcases DenseRecovery.core_cases old with ⟨q,hq,rfl⟩ | ⟨u,_,q,hq,rfl⟩
    · simpa using width q hq
    · simpa [PolarityChange.row] using ((SignedAttachments.block_distinct u).1 q hq).1.le
  · exact le_rfl

theorem one_port_local_of_no_empty {f : CNF Nat} (noEmpty : [] ∉ f) :
    TwoTerminal.localRows (complete f) (interior f) = complete f := by
  apply List.filter_eq_self.mpr
  intro r hr
  apply (TwoTerminal.touches_iff _ _).mpr
  have nonHub : ∃ l ∈ r, l.1 ≠ 0 := by
    rcases DenseCore.row_cases hr with fromCore | ⟨u,_,v,_,_,rfl⟩
    · have notEmpty : r ≠ [] := by
        rcases DenseRecovery.core_cases fromCore with ⟨q,hq,rfl⟩ | ⟨u,_,q,hq,rfl⟩
        · intro he
          have len : q.length = 0 := by simpa using congrArg List.length he
          exact noEmpty ((List.length_eq_zero_iff.mp len) ▸ hq)
        · have len := ((SignedAttachments.block_distinct u).1 q hq).1
          intro he
          simpa [PolarityChange.row,len] using congrArg List.length he
      obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r notEmpty
      have live : l.1 ∈ (DenseCore.core f).vars :=
        CNF.mem_vars.mpr ⟨r,fromCore,l.2,by simpa only [Prod.eta] using hl⟩
      rw [DenseCore.core_vars] at live
      obtain ⟨q,_,same⟩ := List.mem_map.mp live
      exact ⟨l,hl,same ▸ DenseCore.shift_ne_zero q⟩
    · exact ⟨(shift u,pairSign u v),DenseCore.mem_link.mpr ⟨rfl,.inr (.inl rfl)⟩,DenseCore.shift_ne_zero u⟩
  obtain ⟨l,hl,away⟩ := nonHub
  have live : l.1 ∈ (complete f).distinctVars := CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩)
  exact ⟨l,hl,List.mem_filter.mpr ⟨live,by simp [away]⟩⟩

private theorem roots_of_count {f : CNF Nat} (count : 1 < f.numVars) : HasTwoRoots f := by
  have size : 1 < f.distinctVars.toFinset.card := by
    rw [List.toFinset_card_of_nodup (CNF.nodup_distinctVars f),CNF.length_distinctVars]
    exact count
  obtain ⟨u,hu,v,hv,apart⟩ := Finset.one_lt_card.mp size
  exact ⟨u,List.mem_toFinset.mp hu,v,List.mem_toFinset.mp hv,apart⟩

theorem expander_positive_phase (n : Nat) (large : 8640000 < n) :
    ∃ f : CNF Nat,
      CompletePrimal (complete f) ∧
      (ThreePortEdges.boundary (TwoTerminal.localRows (complete f) (interior f)) (interior f)).toFinset = {0} ∧
      TwoTerminal.localRows (complete f) (interior f) = complete f ∧
      RowBound (complete f) 3 ∧
      Probe.scan 2 ((complete f).restrict 0 false) = true ∧
      prepare (complete f) = (complete f).restrict 0 true ∧
      ¬ ((complete f).restrict 0 true).Satisfiable ∧
      ((complete f).restrict 0 true).length ≤ 46*(n*2^120*120) ∧
      n ≤ 2160000*(3+3*((complete f).restrict 0 true).length) ∧
      ∀ k, 2160000*(3+k) < n →
        Probe.scan k ((complete f).restrict 0 true) = false ∧ Probe.scan k (complete f) = false := by
  obtain ⟨f,unsat,width,small,lower⟩ := expander_refutation_barrier n (by omega)
  have forceSize := lower (3+f.numVars) (Nat.le_add_right 3 _) (trace_width (Probe.trace_of_unsat f unsat) width)
  have roots := roots_of_count (f := f) (by omega)
  have noEmpty : [] ∉ f := by
    intro empty
    have impossible := lower 3 le_rfl (row_input width [] empty)
    omega
  have absent := Probe.trace_scan 2 _ (hub_trace roots)
  have count : f.numVars ≤ 3*f.length := by
    exact (List.toFinset_card_le f.vars).trans (CNF.length_vars_le_mul_length width)
  have output : ((complete f).restrict 0 true).length ≤ 46*f.length := by
    have rows := pinned_linear_bound f
    omega
  let p := (complete f).restrict 0 true
  have no : ¬ p.Satisfiable := fun yes => unsat ((DenseCore.complete_sat f).mp ((true_phase_sat absent).mp yes))
  have size : n ≤ 2160000*(3+3*p.length) := by
    have widthP : RowBound p 3 := restrict_bound (complete_width width) 0 true
    have vars : p.numVars ≤ 3*p.length :=
      (List.toFinset_card_le p.vars).trans (CNF.length_vars_le_mul_length widthP)
    have moved := (positive_trace_iff roots p.numVars).mp (Probe.trace_of_unsat p no)
    have minimum := lower (3+p.numVars) (Nat.le_add_right 3 _) (trace_width moved width)
    exact minimum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left vars _))
  refine ⟨f,complete_primal roots,one_port_boundary roots,one_port_local_of_no_empty noEmpty,complete_width width,absent,
    prepare_complete roots,
    no,output.trans (Nat.mul_le_mul_left 46 small),size,?_⟩
  intro k fits
  have fails : Probe.scan k f = false := by
    apply Bool.eq_false_iff.mpr
    intro reply
    exact (not_le_of_gt fits) (lower (3+k) (Nat.le_add_right 3 k)
      (trace_width (Probe.scan_trace k f reply) width))
  simpa only [positive_scan_eq roots,raw_scan_eq] using And.intro fails fails

theorem every_fixed_depth_misses_positive (k : Nat) :
    ∃ f : CNF Nat, Probe.scan 2 ((complete f).restrict 0 false) = true ∧
      ¬ ((complete f).restrict 0 true).Satisfiable ∧ Probe.scan k ((complete f).restrict 0 true) = false := by
  let n := 2160000*(k+4)+1
  obtain ⟨f,_,_,_,_,refutation,_,no,_,_,bound⟩ := expander_positive_phase n (by dsimp [n]; omega)
  exact ⟨f,refutation,no,(bound k (by dsimp [n]; omega)).1⟩

end CanonicalResidual.DenseHub
