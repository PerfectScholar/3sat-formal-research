import ResidualSignedChoiceHallCoverageAnchorSharedNative
import ResidualSignedChoiceHallCoverageAnchorPureBarrier

/-! A single pinned name cannot start the shared propagation in a wide distinct-row core. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1300000

theorem collect_empty_without_units {p : Frame}
    (shape : ∀ r ∈ p.1, 2 ≤ r.length ∧ r.Nodup) : collect p = [] := by
  have fixed : step (p,[]) = [] := by
    by_contra nonempty
    obtain ⟨l,used⟩ := List.exists_mem_of_ne_nil _ nonempty
    have enabled : p.1.any (enables [] l) = true := by
      simpa only [learns,List.contains_nil,Bool.false_or] using (List.mem_filter.mp used).2
    obtain ⟨r,hr,hit⟩ := List.any_eq_true.mp enabled
    obtain ⟨large,unique⟩ := shape r hr
    have same (k : Literal Nat) (atR : k ∈ r) : k = l := by
      have here := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hit).2 k atR
      simpa only [List.contains_nil,Bool.or_false,beq_iff_eq] using here
    rcases r with _ | ⟨a,_ | ⟨b,tail⟩⟩
    · simp at large
    · simp at large
    have equals := (same a List.mem_cons_self).trans (same b (List.mem_cons_of_mem _ List.mem_cons_self)).symm
    apply (List.nodup_cons.mp unique).1
    rw [equals]
    exact List.mem_cons_self
  have stays (n : Nat) : (fun known => step (p,known))^[n] [] = [] := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,fixed]
  exact stays _

theorem restrict_keeps_two {f : CNF Nat} (shape : ∀ r ∈ f, 3 ≤ r.length ∧ r.Nodup)
    (v : Nat) (b : Bool) : ∀ r ∈ f.restrict v b, 2 ≤ r.length ∧ r.Nodup := by
  intro r used
  obtain ⟨s,hs,_,rfl⟩ := CNF.mem_restrict.mp used
  obtain ⟨size,unique⟩ := shape s hs
  have asErase : s.filter (fun l => decide (l ≠ (v,!b))) = s.erase (v,!b) := by
    rw [unique.erase_eq_filter]
    apply List.filter_congr
    intro l _
    change decide (l ≠ (v,!b)) = (!(l == (v,!b)))
    have equality : (l == (v,!b)) = decide (l = (v,!b)) := by
      rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
    simp [equality]
  rw [asErase]
  have lower := List.le_length_erase (l := s) (a := (v,!b))
  exact ⟨by omega,unique.sublist List.erase_sublist⟩

theorem extract_empty_if_ternary {f : CNF Nat} (shape : ∀ r ∈ f, 3 ≤ r.length ∧ r.Nodup) :
    extract f = [] := by
  by_contra nonempty
  obtain ⟨⟨u,v,b⟩,used⟩ := List.exists_mem_of_ne_nil _ nonempty
  have proved := (extract_spec.mp used).2.2.2
  have empty : collect (f.restrict u false,vocabulary f) = [] :=
    collect_empty_without_units (restrict_keeps_two shape u false)
  have left := (Bool.and_eq_true_iff.mp proved).1
  change (collect (f.restrict u false,vocabulary f)).contains (v,b) = true at left
  simp [empty] at left

theorem narrow_fixed_if_ternary {f : CNF Nat} (shape : ∀ r ∈ f, 3 ≤ r.length ∧ r.Nodup) :
    narrow f = f := narrow_of_empty (extract_empty_if_ternary shape)

theorem coupled_refinement_fixed (f : CNF Nat) :
    refineRows (table (PureCleanup.coupledImage f)) = PureCleanup.reduce (table (PureCleanup.coupledImage f)) := by
  change narrow (PureCleanup.reduce (table (PureCleanup.coupledImage f))) = _
  apply narrow_fixed_if_ternary
  intro r used
  rw [PureCleanup.coupled_reduce_fixed f] at used
  have wide := (PureCleanup.coupled_quotient_width f r used).ge
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp used
  exact ⟨wide,List.nodup_dedup q⟩

theorem coupled_shared_run (f : CNF Nat) : run (PureCleanup.coupledImage f) = none := by
  have same : attempt (PureCleanup.coupledImage f) = PureCleanup.attempt (PureCleanup.coupledImage f) := by
    simp only [attempt,PureCleanup.attempt,coupled_refinement_fixed f]
  calc
    run (PureCleanup.coupledImage f) = PureCleanup.run (PureCleanup.coupledImage f) := by
      rw [run,PureCleanup.run,same]
    _ = none := PureCleanup.coupled_image_fixed f

theorem P_eq_NP_of_shared_fixed_solver (ask : SignQuery → Bool)
    (runtime : ComputableInPolyTime ask encSignQuery encBool)
    (correct : ∀ q, run q = none → (ask q = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q)))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => ask (PureCleanup.coupledImage f))
    (runtime.comp PureCleanup.coupled_image_poly)
    (fun f => (correct _ (coupled_shared_run f)).trans (PureCleanup.coupled_image_exact f))
    enc

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases
