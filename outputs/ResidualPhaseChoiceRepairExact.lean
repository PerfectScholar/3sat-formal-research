import ResidualPhaseChoiceRepair

namespace CanonicalResidual.ProjectionWidth.ChoiceRepair

open Cslib.Logic.PL
open ChoicePair (Domain Choice Relation State offer allowed Model Unique others)
open ChoiceHelly (Selects Witness)
open BinaryAffine (Lit blocked summary boundary binaryCore)

theorem validates_model {before : Relation} {target : Choice} {after : State}
    (unique : Unique after) (pass : validates before target after = true)
    {w : Nat → Lit} (source : Selects after w) :
    ∃ a, Selects after a ∧ ∀ d ∈ after.1, allowed before target (offer d (a d.2)) = true := by
  let lookup (i : Nat) := after.1.find? (fun d => decide (d.2 = i))
  let a (i : Nat) := (lookup i).elim (w i) (fun d => image before target d (w i))
  have picks (d : Domain) (hd : d ∈ after.1) : lookup d.2 = some d := by
    cases h : lookup d.2 with
    | none =>
      exact (List.find?_eq_none.mp h d hd (by simp)).elim
    | some e =>
      have same := of_decide_eq_true (List.find?_some (p := fun row : Domain => decide (row.2 = d.2)) h)
      have eq : e = d := ChoicePair.eq_of_id unique (List.mem_of_find?_eq_some h) hd
        same
      rw [eq]
  have selected (d : Domain) (hd : d ∈ after.1) : a d.2 = image before target d (w d.2) := by
    simp only [a,picks d hd,Option.elim_some]
  let all := moves before target after.1
  have passed := Bool.and_eq_true_iff.mp pass
  have known (d : Domain) (hd : d ∈ after.1) : move before target d (w d.2) ∈ all :=
    move_mem hd (source.1 d hd)
  refine ⟨a,⟨?_,?_⟩,?_⟩
  · intro d hd
    rw [selected d hd]
    exact image_mem (source.1 d hd)
  · intro d hd e he diff
    rw [selected d hd,selected e he]
    have test := List.all_eq_true.mp (List.all_eq_true.mp passed.2 _ (known d hd)) _ (known e he)
    have prior := source.2 d hd e he diff
    change (if (d.2 != e.2) && allowed after.2 (offer d (w d.2)) (offer e (w e.2)) then
      allowed after.2 (offer d (image before target d (w d.2))) (offer e (image before target e (w e.2))) else true) = true at test
    simpa [diff,prior] using test
  · intro d hd
    rw [selected d hd]
    exact List.all_eq_true.mp passed.1 _ (known d hd)

private theorem projection_unique {s : State} {r : Domain} (unique : Unique s) :
    Unique (ChoiceHelly.project s r) := by
  change (((others s.1 r).map (ChoicePair.restrict s.2 r)).map Prod.snd).Nodup
  rw [List.map_map]
  exact ((List.filter_sublist (l := s.1)).map Prod.snd).nodup unique

theorem forward_to_project {s : State} {r : Domain} (used : r ∈ s.1) {w : Nat → Lit}
    (original : Selects s w) : Selects (ChoiceHelly.project s r) w := by
  have old {d : Domain} (hd : d ∈ others s.1 r) : d ∈ s.1 ∧ d.2 ≠ r.2 := by
    simpa only [bne_iff_ne] using List.mem_filter.mp hd
  have accessible (d : Domain) (hd : d ∈ others s.1 r) : allowed s.2 (offer r (w r.2)) (offer d (w d.2)) = true :=
    original.2 r used d (old hd).1 (Ne.symm (old hd).2)
  constructor
  · intro d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    exact List.mem_filter.mpr ⟨original.1 p (old hp).1,
      List.any_eq_true.mpr ⟨w r.2,original.1 r used,accessible p hp⟩⟩
  · intro p hp q hq diff
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
    exact (ChoiceHelly.allowed_constrain ..).mpr ⟨original.2 d (old hd).1 e (old he).1 diff,
      List.any_eq_true.mpr ⟨w r.2,original.1 r used,Bool.and_eq_true_iff.mpr ⟨accessible d hd,accessible e he⟩⟩⟩

theorem repair_lifts {s : State} {r : Domain} (unique : Unique s) (used : r ∈ s.1)
    (can : eligible s r = true) {w : Nat → Lit} (source : Selects (ChoiceHelly.project s r) w) :
    ∃ a, Selects s a := by
  obtain ⟨z,hz,pass⟩ := List.any_eq_true.mp can
  obtain ⟨new,valid,allowed_z⟩ := validates_model (projection_unique unique) pass source
  have canLift : Witness s r new := by
    refine ⟨z,hz,fun d hd => ?_⟩
    have saved : ChoicePair.restrict s.2 r d ∈ (ChoiceHelly.project s r).1 := List.mem_map_of_mem hd
    exact allowed_z (ChoicePair.restrict s.2 r d) saved
  obtain ⟨a,ha,_⟩ := (ChoiceHelly.extension_iff_witness unique used valid).mpr canLift
  exact ⟨a,ha⟩

theorem project_model_iff {s : State} {r : Domain} (unique : Unique s) (used : r ∈ s.1)
    (can : eligible s r = true) : Model (ChoiceHelly.project s r) ↔ Model s := by
  constructor
  · rintro ⟨w,source⟩
    exact repair_lifts unique used can source
  · rintro ⟨w,source⟩
    exact ⟨w,forward_to_project used source⟩

theorem advance_exact {s : State} (unique : Unique s) :
    Unique (advance s) ∧ (Model (advance s) ↔ Model s) := by
  by_cases empty : ChoicePair.emptyDomain s = true
  · simpa only [advance,empty,ite_true,iff_self,and_true] using unique
  cases chosen : pick s with
  | none => simpa [advance,empty,chosen] using unique
  | some r =>
    rw [advance,ite_eq_right empty,chosen]
    exact ⟨projection_unique unique,project_model_iff unique (List.mem_of_find?_eq_some chosen) (List.find?_some chosen)⟩

theorem sweep_exact {s : State} (unique : Unique s) : Model (sweep s) ↔ Model s := by
  have inv (n : Nat) : Unique (advance^[n] s) ∧ (Model (advance^[n] s) ↔ Model s) := by
    induction n with
    | zero => exact ⟨unique,Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have step := advance_exact ih.1
      exact ⟨step.1,step.2.trans ih.2⟩
  exact (inv _).2

theorem run_exact {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names : List Lit} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped names rows) {b : Bool}
    (done : run (summary base names) rows = some b) : b = true ↔ ¬ ChoiceLeaf.Models base rows := by
  let table := summary base names
  have no := BinaryAffine.summary_blocks_iff wide (names := names) (pins := []) (by simp)
  have yes := ChoicePath.unblocked_iff wide (names := names) (pins := []) (by simp)
  by_cases blockedAll : blocked table [] = true
  · have eq : b = true := by simpa [run,table,blockedAll] using done.symm
    have unsat : ¬ ChoiceLeaf.Models base rows := fun ⟨a,ha,_⟩ => no.mp blockedAll ⟨a,ha,by simp [BoundaryStates.Fits]⟩
    exact ⟨fun _ => unsat,fun _ => eq⟩
  · obtain ⟨a,core,_⟩ := yes.mp (Bool.eq_false_iff.mpr blockedAll)
    have output : ChoicePair.decideResidual (sweep (ChoicePair.start table rows)) = some b := by
      change (if blocked table [] then some true else ChoicePair.decideResidual (sweep (ChoicePair.start table rows))) = some b at done
      rwa [ite_eq_right blockedAll] at done
    exact (ChoicePair.residual_exact output).trans
      (not_congr ((sweep_exact (ChoicePair.start_unique table rows)).trans (ChoicePair.start_exact wide ⟨a,core⟩ scope)))

theorem attempt_exact {f : CNF Nat} {b : Bool} (done : attempt f = some b) : b = true ↔ ¬ f.Satisfiable := by
  have scope : ChoiceLeaf.Scoped (boundary f) (ChoicePath.remaining f) := fun r hr l hl =>
    ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,l.2,hl⟩))
  have pair : ChoiceLeaf.Models (binaryCore f) (ChoicePath.remaining f) ↔ f.Satisfiable := by
    constructor
    · rintro ⟨a,base,later⟩
      refine ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => ?_)⟩
      by_cases bin : r.length ≤ 2
      · exact (CNF.eval_eq_true_iff ..).mp base r (List.mem_filter.mpr ⟨hr,by simp [bin]⟩)
      · exact (CNF.eval_eq_true_iff ..).mp later r (List.mem_filter.mpr ⟨hr,by simp [Nat.lt_of_not_ge bin]⟩)
    · rintro ⟨a,yes⟩
      have part := (CNF.eval_eq_true_iff ..).mp yes
      exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r h => part r (List.mem_filter.mp h).1),
        (CNF.eval_eq_true_iff ..).mpr (fun r h => part r (List.mem_filter.mp h).1)⟩
  exact (run_exact (BinaryAffine.binaryCore_width f) scope done).trans (not_congr pair)

theorem refute_exact {f : CNF Nat} {b : Bool} (done : refute f = some b) : b = true ↔ ¬ f.Satisfiable := by
  cases prior : attempt f with
  | none => exact ChoiceHelly.refute_exact (by simpa [refute,prior] using done)
  | some bit =>
    have eq : bit = b := by simpa [refute,prior] using done
    subst b
    exact attempt_exact prior

end CanonicalResidual.ProjectionWidth.ChoiceRepair

#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.validates_model
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.project_model_iff
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.refute_exact
