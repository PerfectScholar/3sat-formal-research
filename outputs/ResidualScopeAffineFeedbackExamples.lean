import ResidualScopeAffineFeedbackNative
import ResidualScopeAffineSamplesExamples
import ResidualAffineParity

/-! Two previous screens miss opposite requirements on the same name. -/
namespace CanonicalResidual.ScopeAffineFeedback

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table value)
open ScopeConsistency (Tables parityRows mass emptyTable)
open ScopeAffineSamples (AffineReads affineReads_congr affineReads_triple row_affine xorTriple visible board board_exact)

def bridge (charge : Bool) : CNF Nat :=
  parityRows 0 1 8 charge ++ parityRows 2 3 4 false ++ parityRows 5 6 7 false ++
  parityRows 2 5 9 false ++ parityRows 0 3 6 false ++ parityRows 1 4 7 false ++
  parityRows 8 9 10 false ++ [[(10,false),(11,true)],[(10,false),(12,true)],[(11,false),(12,false)]]

private def original : Tables := ScopeConsistency.tables (bridge true)
private def lifted : Tables := ScopePairLift.lift original

private def laws : XORSAT.System :=
  [⟨[0,1,8],true⟩,⟨[2,3,4],false⟩,⟨[5,6,7],false⟩,⟨[2,5,9],false⟩,
    ⟨[0,3,6],false⟩,⟨[1,4,7],false⟩,⟨[8,9,10],false⟩]

private theorem pinned_laws_inconsistent : ¬ XORSAT.Satisfiable (⟨[10],false⟩ :: laws) := by
  apply AffineCertificate.odd_balanced_unsat
  · apply AffineCertificate.balanced_of_pairs (es := List.range 11)
    decide +kernel
  · decide +kernel

set_option maxRecDepth 17000 in
private theorem laws_available : ∀ e ∈ laws, ∃ t ∈ original, e.vars ⊆ t.1 ∧
    ∀ w ∈ t.2, e.Holds (value t.1 w) := by decide +kernel

theorem board_forces_terminal {b : Nat → Bool} (valid : (board lifted).Holds b) : b (visible 10) = true := by
  let a := b ∘ visible
  have charts := (board_exact lifted a).mp ⟨b,valid,fun _ => rfl⟩
  have roots : laws.Holds a := by
    intro e he
    obtain ⟨t,listed,visibleNames,rowsExact⟩ := laws_available e he
    have base : t ∈ lifted := List.mem_append_left _ listed
    exact ScopeAffineSamples.equation_transfer (charts t base) e visibleNames rowsExact
  by_contra failure
  have off : b (visible 10) = false := Bool.eq_false_iff.mpr failure
  apply pinned_laws_inconsistent
  refine ⟨a,fun e used => ?_⟩
  rcases List.mem_cons.mp used with rfl | tail
  · change (b (visible 10)) + 0 = false
    rw [add_zero,off]
  · exact roots e tail

private def atIndex (i : Nat) : Table := (original[i]?).getD ([],[])
private def target : Table := ScopePairLift.fuse (atIndex 7) (atIndex 8)
private def denying : Table := atIndex 9

private theorem target_listed : target ∈ lifted := by
  exact ScopePairLift.join_occurs (ts := original) (i := 7) (j := 8)
    (by decide +kernel) (by decide +kernel) (by decide)

private theorem denying_listed : denying ∈ lifted := by
  have listed : denying ∈ original := List.mem_of_getElem? (i := 9) (by decide +kernel)
  exact List.mem_append_left _ listed

private theorem target_scope : 10 ∈ target.1 := by decide +kernel

private theorem target_lacks_overlap : ∀ w ∈ target.2, value target.1 w 10 = true →
    ∀ z ∈ denying.2, ScopeConsistency.agrees target denying w z = false := by decide +kernel

private theorem retained_checks {ts : Tables} {t : Table} {w : List Bool} (present : w ∈ (retain ts t).2) :
    w ∈ t.2 ∧ ScopeConsistency.supported ts t w = true ∧
      testWord (projectFor (board ts) t) t w = true := by
  have kept := List.mem_filter.mp present
  exact ⟨kept.1,Bool.and_eq_true_iff.mp kept.2⟩

private theorem target_empty : (retain lifted target).2 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w present
  obtain ⟨old,local_,affine⟩ := retained_checks (ts := lifted) (t := target) present
  obtain ⟨b,ok,bits⟩ := (testWord_exact (board lifted) target w).mp affine
  have on : value target.1 w 10 = true := (bits 10 target_scope).symm.trans (board_forces_terminal ok)
  obtain ⟨z,hz,yes⟩ := (ScopeConsistency.supported_exact ..).mp local_ denying denying_listed
  have no := target_lacks_overlap w old on z hz
  exact Bool.false_ne_true (no.symm.trans yes)

theorem first_feedback_rejects : emptyTable (advance lifted) = true :=
  List.any_eq_true.mpr ⟨retain lifted target,List.mem_map_of_mem target_listed,by simp [target_empty]⟩

private theorem enough : 1 ≤ mass lifted := by
  have has : ∃ w ∈ target.2, True := by decide +kernel
  obtain ⟨w,hw,_⟩ := has
  have h := List.mem_flatMap.mpr ⟨target,target_listed,hw⟩
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem h)

theorem bridge_feedback_decides : attempt (bridge true) = some false := by
  have hit : reject original = true := empty_close_of_prefix (n := 1) enough first_feedback_rejects
  have shape : NAE.SharedSelectors.widthCheck (bridge true) = true := by decide +kernel
  have raw : rejectEarly (ScopeConsistency.tables (bridge true)) = true :=
    (rejectEarly_exact _).trans hit
  simp only [attempt,shape,raw,Bool.and_self,ite_true]

private def OldAssignment (v : Nat) : Bool := v == 8 || v == 10

private def HasOddCertificate (t : Table) : Prop :=
  (∃ w ∈ t.2, ∀ v ∈ t.1, value t.1 w v = OldAssignment v) ∨
  (∃ w ∈ t.2, ∃ z ∈ t.2, ∃ k ∈ t.2,
    ∀ v ∈ t.1, xorTriple (value t.1 w) (value t.1 z) (value t.1 k) v = OldAssignment v)

private instance (t : Table) : Decidable (HasOddCertificate t) := by unfold HasOddCertificate; infer_instance

private theorem certificate_affine {t : Table} (proof : HasOddCertificate t) : AffineReads t OldAssignment := by
  rcases proof with ⟨w,used,same⟩ | ⟨w,hw,z,hz,k,hk,same⟩
  · exact (affineReads_congr same).mp (row_affine used)
  · exact (affineReads_congr (t := t) same).mp (affineReads_triple t _ _ _
      (row_affine hw) (row_affine hz) (row_affine hk))

set_option maxRecDepth 25000 in
set_option maxHeartbeats 6000000 in
theorem old_affine_misses : ScopeAffineSamples.attempt (bridge true) = none := by
  have all : ∀ t ∈ lifted, HasOddCertificate t := by decide +kernel
  obtain ⟨b,holds,_⟩ := (ScopeAffineSamples.board_joint_hull original OldAssignment).mpr
    (fun t ht => certificate_affine (all t ht))
  have yes : XORSAT.solve (board (ScopeAffineSamples.pairSamples (ScopeConsistency.tables (bridge true)))) = true :=
    (XORSAT.solve_eq_true_iff _).mpr ⟨b,holds⟩
  simp only [ScopeAffineSamples.attempt,ScopeAffineSamples.refutes,yes,Bool.not_true,Bool.and_false,
    Bool.false_eq_true,ite_false]

private def selectRows (ts : Tables) (keep : List Nat) : Tables :=
  match ts,keep with
  | t :: rest,m :: ms =>
    (t.1,(t.2.zipIdx.filter (fun w => m.testBit w.2)).map Prod.fst) :: selectRows rest ms
  | ts,_ => ts

private theorem selected_below (ts : Tables) (keep : List Nat) : ScopeConsistency.Below (selectRows ts keep) ts := by
  induction ts generalizing keep with
  | nil => exact List.Forall₂.nil
  | cons t ts ih =>
    cases keep with
    | nil => exact List.forall₂_same.mpr (fun _ _ => ⟨rfl,fun _ hw => hw⟩)
    | cons m ms =>
      apply List.Forall₂.cons ?_ (ih ms)
      refine ⟨rfl,?_⟩
      intro w used
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
      exact List.fst_mem_of_mem_zipIdx (List.mem_filter.mp hq).1

private def survivors : Tables := selectRows lifted
  [15, 15, 15, 15, 15, 15, 9, 15, 15, 63, 65535,
   65535, 27030, 255, 255, 150, 3994575, 3994575, 16777215, 65535, 255, 255,
   255, 39321, 3994575, 3994575, 16777215, 255, 255, 255, 39321, 3994575, 3994575,
   16777215, 65535, 65535, 105, 3994575, 3994575, 16777215, 65535, 39321, 3994575, 3994575,
   16777215, 39321, 3994575, 3994575, 16777215, 3855, 3855, 16515135, 13311, 4095, 4095]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 14500000 in
theorem old_overlap_misses : ScopePairLift.attempt (bridge true) = none := by
  have fixed : ScopePairLift.pass survivors = survivors := by decide +kernel
  have live : emptyTable survivors = false := by decide +kernel
  have sub : ScopeConsistency.Below survivors (ScopePairLift.lift original) := selected_below lifted _
  have earlier : ScopePairLift.reject (ScopeConsistency.tables (bridge true)) = false :=
    ScopeAffineSamples.fixed_subtables_prevent_refutation sub ((ScopePairLift.pass_eq _).symm.trans fixed) live
  simp only [ScopePairLift.attempt,earlier,Bool.and_false,Bool.false_eq_true,ite_false]

theorem bridge_entry_refutes : run (bridge true) = some false := by
  simp only [run,afterAffine,old_affine_misses,bridge_feedback_decides,Option.orElse_none,Option.orElse_some]

theorem bridge_even_sat : (bridge false).Satisfiable := ⟨fun _ => false,by decide +kernel⟩

theorem bridge_even_not_refuted : attempt (bridge false) = none := by
  cases ans : attempt (bridge false) with
  | none => rfl
  | some b =>
    have yes := (attempt_exact ans).mpr bridge_even_sat
    subst b
    simp [attempt] at ans

end CanonicalResidual.ScopeAffineFeedback
