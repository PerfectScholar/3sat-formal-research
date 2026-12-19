import ResidualPhaseChoiceRepairSynthesis

namespace CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Domain Choice Relation State offer allowed Model Unique others)
open ChoiceHelly (Selects Witness)
open BinaryAffine (Lit blocked summary boundary binaryCore)

private theorem candidates_sound {before : Relation} {target : Choice} {d : Domain} {x : Lit}
    (used : x ∈ d.1) {a : Choice} (valid : a ∈ candidates before target d x) :
    a.1 = d.2 ∧ a.2 ∈ d.1 ∧ allowed before target a = true := by
  by_cases good : allowed before target (offer d x) = true
  · rw [candidates,ite_eq_left good,List.mem_singleton] at valid
    subst a
    exact ⟨rfl,used,good⟩
  · rw [candidates,ite_eq_right good] at valid
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp valid
    exact ⟨rfl,(List.mem_filter.mp hy).1,(List.mem_filter.mp hy).2⟩

theorem assignment_repairs {before : Relation} {target : Choice} {after : State}
    (pass : check before target after = true) :
    Simultaneous after.2 (entries before target after.1).zipIdx
      (fun i => image i (TwoSAT.assignment (query before target after) i.2)) := by
  have live := TwoSAT.eval_assignment_of_mem ((TwoSAT.solve_eq_true_iff_mem _).mp pass)
  exact realized ((encode_exact _ _ _).mp live)

theorem check_repairs {before : Relation} {target : Choice} {after : State}
    (unique : Unique after) (pass : check before target after = true) {w : Nat → Lit}
    (source : Selects after w) :
    ∃ a, Selects after a ∧ ∀ d ∈ after.1, allowed before target (offer d (a d.2)) = true := by
  classical
  let pool := entries before target after.1
  let replace (i : Indexed) := image i (TwoSAT.assignment (query before target after) i.2)
  have fixed : Simultaneous after.2 pool.zipIdx replace := assignment_repairs pass
  have found (k : Nat) (active : k ∈ after.1.map Prod.snd) :
      ∃ i ∈ pool.zipIdx, i.1.1 = (k,w k) := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp active
    let e : Entry := (offer d (w d.2),candidates before target d (w d.2))
    have seen : e ∈ pool := List.mem_flatMap.mpr ⟨d,hd,List.mem_map_of_mem (source.1 d hd)⟩
    obtain ⟨k,hk,same⟩ := List.mem_iff_getElem.mp seen
    exact ⟨(e,k),List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hk,same]),rfl⟩
  let selected (k : Nat) : Indexed :=
    if active : k ∈ after.1.map Prod.snd then (found k active).choose else (((k,w k),[]),0)
  let a (k : Nat) : Lit := (replace (selected k)).2
  have source_index (d : Domain) (hd : d ∈ after.1) :
      selected d.2 ∈ pool.zipIdx ∧ (selected d.2).1.1 = offer d (w d.2) := by
    let active := List.mem_map_of_mem (f := Prod.snd) hd
    rw [show selected d.2 = (found d.2 active).choose from dite_eq_left active]
    exact (found d.2 active).choose_spec
  have good (d : Domain) (hd : d ∈ after.1) :
      replace (selected d.2) = offer d (a d.2) ∧ a d.2 ∈ d.1 ∧
      allowed before target (offer d (a d.2)) = true := by
    have made := List.fst_mem_of_mem_zipIdx (source_index d hd).1
    obtain ⟨row,inRows,fromRow⟩ := List.mem_flatMap.mp made
    obtain ⟨l,inRow,eq⟩ := List.mem_map.mp fromRow
    have same : row.2 = d.2 :=
      congrArg (fun e : Entry => e.1.1) eq |>.trans (congrArg Prod.fst (source_index d hd).2)
    have identify := ChoicePair.eq_of_id unique inRows hd same
    subst row
    have test := fixed.1 (selected d.2) (source_index d hd).1
    rw [← eq] at test
    obtain ⟨tag,member,allowedTarget⟩ := candidates_sound inRow test
    have offer_eq : replace (selected d.2) = offer d (a d.2) := Prod.ext tag rfl
    exact ⟨offer_eq,member,by simpa only [← offer_eq] using allowedTarget⟩
  refine ⟨a,⟨fun d hd => (good d hd).2.1,?_⟩,fun d hd => (good d hd).2.2⟩
  intro d hd e he distinct
  have test := fixed.2 (selected d.2) (source_index d hd).1 (selected e.2) (source_index e he).1
  rw [(source_index d hd).2,(source_index e he).2,(good d hd).1,(good e he).1] at test
  have allowedSource := source.2 d hd e he distinct
  change allowed after.2 (d.2,w d.2) (e.2,w e.2) = true at allowedSource
  simpa [ChoiceRepair.pairTest,offer,distinct,allowedSource] using test

private theorem projected_unique {s : State} {r : Domain} (unique : Unique s) :
    Unique (ChoiceHelly.project s r) := by
  change (((others s.1 r).map (ChoicePair.restrict s.2 r)).map Prod.snd).Nodup
  rw [List.map_map]
  exact ((List.filter_sublist (l := s.1)).map Prod.snd).nodup unique

theorem projected_width {s : State} {r : Domain} (width : ∀ d ∈ s.1, d.1.length ≤ 3) :
    ∀ d ∈ (ChoiceHelly.project s r).1, d.1.length ≤ 3 := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
  exact (ChoicePair.restrict_sublist s.2 r e).length_le.trans (width e (List.mem_filter.mp he).1)

theorem start_width (table : CNF Nat) {rows : CNF Nat} (width : ∀ r ∈ rows, r.length ≤ 3) :
    ∀ d ∈ (ChoicePair.start table rows).1, d.1.length ≤ 3 := by
  intro d hd
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx hd)
  rw [← eq]
  exact (List.length_filter_le ..).trans (width r hr)

theorem eligible_exact {s : State} {r : Domain} (width : ∀ d ∈ s.1, d.1.length ≤ 3) :
    eligible s r = true ↔
      ∃ z ∈ r.1, ∃ fix, Simultaneous (ChoiceHelly.project s r).2
        (entries s.2 (offer r z) (ChoiceHelly.project s r).1).zipIdx fix := by
  simp only [eligible,List.any_eq_true]
  exact exists_congr (fun z => and_congr_right (fun _ => check_exact (projected_width width)))

theorem first_choice_implies_check {before : Relation} {target : Choice} {after : State}
    (pass : ChoiceRepair.validates before target after = true) : check before target after = true := by
  let all := ChoiceRepair.moves before target after.1
  have passed := Bool.and_eq_true_iff.mp pass
  have localSlot (d : Domain) (hd : d ∈ after.1) (x : Lit) (hx : x ∈ d.1) (k : Nat) :
      slot (((offer d x,candidates before target d x),k) : Indexed) false =
        some (ChoiceRepair.move before target d x).2 := by
    have mem : ChoiceRepair.move before target d x ∈ all := ChoiceRepair.move_mem hd hx
    have good := List.all_eq_true.mp passed.1 _ mem
    by_cases same : allowed before target (offer d x) = true
    · simp [slot,candidates,ChoiceRepair.move,ChoiceRepair.image,same]
    · cases hit : d.1.find? (fun y => allowed before target (offer d y)) with
      | none => simp [ChoiceRepair.move,ChoiceRepair.image,same,hit] at good
      | some y => simp [slot,candidates,ChoiceRepair.move,ChoiceRepair.image,same,hit,List.head?_map]
  have realizes (i : Indexed) (hi : i ∈ (entries before target after.1).zipIdx) :
      ∃ m ∈ all, m.1 = i.1.1 ∧ slot i false = some m.2 := by
    obtain ⟨⟨c,cs⟩,k⟩ := i
    obtain ⟨d,hd,found⟩ := List.mem_flatMap.mp (List.fst_mem_of_mem_zipIdx hi)
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp found
    have fixed : (offer d x,candidates before target d x) = (c,cs) := eq
    exact ⟨_,ChoiceRepair.move_mem hd hx,congrArg Prod.fst fixed,by rw [← fixed]; exact localSlot d hd x hx k⟩
  apply slots_of_check.mpr
  refine ⟨fun _ => false,fun i hi => ?_,fun i hi j hj => ?_⟩
  · obtain ⟨m,_,_,hit⟩ := realizes i hi
    simp [hit]
  · obtain ⟨m,hm,oldM,im⟩ := realizes i hi
    obtain ⟨n,hn,oldN,jn⟩ := realizes j hj
    have ok := List.all_eq_true.mp (List.all_eq_true.mp passed.2 _ hm) _ hn
    simpa [compatible,image,im,jn,← oldM,← oldN] using ok

theorem project_model_iff {s : State} {r : Domain} (unique : Unique s) (used : r ∈ s.1)
    (can : eligible s r = true) : Model (ChoiceHelly.project s r) ↔ Model s := by
  constructor
  · rintro ⟨w,source⟩
    obtain ⟨z,hz,pass⟩ := List.any_eq_true.mp can
    obtain ⟨a,repaired,also⟩ := check_repairs (projected_unique unique) pass source
    have lift : Witness s r a := by
      refine ⟨z,hz,fun d hd => ?_⟩
      exact also (ChoicePair.restrict s.2 r d) (List.mem_map_of_mem hd)
    obtain ⟨b,valid,_⟩ := (ChoiceHelly.extension_iff_witness unique used repaired).mpr lift
    exact ⟨b,valid⟩
  · rintro ⟨w,source⟩
    exact ⟨w,ChoiceRepair.forward_to_project used source⟩

theorem advance_exact {s : State} (unique : Unique s) : Unique (advance s) ∧ (Model (advance s) ↔ Model s) := by
  by_cases empty : ChoicePair.emptyDomain s = true
  · simpa [advance,empty] using unique
  cases chosen : pick s with
  | none => simpa [advance,empty,chosen] using unique
  | some r =>
    rw [advance,ite_eq_right empty,chosen]
    exact ⟨projected_unique unique,project_model_iff unique (List.mem_of_find?_eq_some chosen)
      (List.find?_some chosen)⟩

theorem sweep_exact {s : State} (unique : Unique s) : Model (sweep s) ↔ Model s := by
  have inv (n : Nat) : Unique (advance^[n] s) ∧ (Model (advance^[n] s) ↔ Model s) := by
    induction n with
    | zero => exact ⟨unique,Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have step := advance_exact ih.1
      exact ⟨step.1,step.2.trans ih.2⟩
  exact (inv _).2

theorem sweep_width {s : State} (width : ∀ d ∈ s.1, d.1.length ≤ 3) :
    ∀ d ∈ (sweep s).1, d.1.length ≤ 3 := by
  have step {t : State} (tall : ∀ d ∈ t.1, d.1.length ≤ 3) : ∀ d ∈ (advance t).1, d.1.length ≤ 3 := by
    by_cases empty : ChoicePair.emptyDomain t = true
    · simpa [advance,empty] using tall
    cases seen : pick t with
    | none => simpa [advance,empty,seen] using tall
    | some r => simpa [advance,empty,seen] using (projected_width (r := r) tall)
  have inv (n : Nat) : ∀ d ∈ (advance^[n] s).1, d.1.length ≤ 3 := by
    induction n with
    | zero => exact width
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step ih
  exact inv _

theorem run_exact {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names : List Lit} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped names rows) {b : Bool}
    (done : run (summary base names) rows = some b) : b = true ↔ ¬ ChoiceLeaf.Models base rows := by
  let table := summary base names
  have no := BinaryAffine.summary_blocks_iff wide (names := names) (pins := []) (by simp)
  have yes := ChoicePath.unblocked_iff wide (names := names) (pins := []) (by simp)
  by_cases blockedAll : blocked table [] = true
  · have eq : b = true := by simpa [run,table,blockedAll] using done.symm
    have unsat : ¬ ChoiceLeaf.Models base rows := fun ⟨a,ha,_⟩ =>
      no.mp blockedAll ⟨a,ha,by simp [BoundaryStates.Fits]⟩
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
  have split : ChoiceLeaf.Models (binaryCore f) (ChoicePath.remaining f) ↔ f.Satisfiable := by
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
  exact (run_exact (BinaryAffine.binaryCore_width f) scope done).trans (not_congr split)

theorem refute_exact {f : CNF Nat} {b : Bool} (done : refute f = some b) : b = true ↔ ¬ f.Satisfiable := by
  cases prior : attempt f with
  | none => exact ChoiceRepair.refute_exact (by simpa [refute,prior] using done)
  | some bit =>
    have eq : bit = b := by simpa [refute,prior] using done
    subst b
    exact attempt_exact prior

end CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis

#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis.check_repairs
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis.assignment_repairs
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis.eligible_exact
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis.first_choice_implies_check
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis.project_model_iff
#print axioms CanonicalResidual.ProjectionWidth.ChoiceRepair.Synthesis.refute_exact
