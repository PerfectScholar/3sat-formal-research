import ResidualPhaseChoiceHelly

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly

open Cslib.Logic.PL
open ChoicePair (Domain Choice Relation State offer allowed joint support others options Model Unique)
open BinaryAffine (Lit blocked summary boundary binaryCore)

/-- Failure of a shared witness can be certified by one blocking choice for
    each available witness. Repetition allows the unary and binary cases. -/
theorem common_of_triples {A B : Type} {pivot : List A} {query : List B}
    (width : pivot.length ≤ 3) (nonempty : pivot ≠ []) (ok : A → B → Bool)
    (pass : ∀ x ∈ query, ∀ y ∈ query, ∀ z ∈ query,
      ∃ w ∈ pivot, ok w x = true ∧ ok w y = true ∧ ok w z = true) :
    ∃ w ∈ pivot, ∀ x ∈ query, ok w x = true := by
  classical
  by_contra h
  have blocker (w : A) (hw : w ∈ pivot) : ∃ x ∈ query, ok w x = false := by
    by_contra miss
    apply h
    refine ⟨w,hw,fun x hx => Bool.eq_true_of_not_eq_false (fun fail => miss ⟨x,hx,fail⟩)⟩
  rcases pivot with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,ds⟩⟩⟩⟩
  · exact nonempty rfl
  · obtain ⟨x,hx,fail⟩ := blocker a (by simp)
    obtain ⟨w,hw,passes,_,_⟩ := pass x hx x hx x hx
    cases List.mem_singleton.mp hw
    exact Bool.false_ne_true (fail.symm.trans passes)
  · obtain ⟨x,hx,failX⟩ := blocker a (by simp)
    obtain ⟨y,hy,failY⟩ := blocker b (by simp)
    obtain ⟨w,hw,passesX,passesY,_⟩ := pass x hx y hy y hy
    rcases List.mem_cons.mp hw with rfl | later
    · exact Bool.false_ne_true (failX.symm.trans passesX)
    · cases List.mem_singleton.mp later
      exact Bool.false_ne_true (failY.symm.trans passesY)
  · obtain ⟨x,hx,failX⟩ := blocker a (by simp)
    obtain ⟨y,hy,failY⟩ := blocker b (by simp)
    obtain ⟨z,hz,failZ⟩ := blocker c (by simp)
    obtain ⟨w,hw,passesX,passesY,passesZ⟩ := pass x hx y hy z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Bool.false_ne_true (failX.symm.trans passesX)
    · exact Bool.false_ne_true (failY.symm.trans passesY)
    · exact Bool.false_ne_true (failZ.symm.trans passesZ)
  · simp at width
    omega

theorem project_unique {s : State} {r : Domain} (unique : Unique s) : Unique (project s r) := by
  change (((others s.1 r).map (ChoicePair.restrict s.2 r)).map Prod.snd).Nodup
  rw [List.map_map]
  exact ((List.filter_sublist (l := s.1)).map Prod.snd).nodup unique

theorem project_exact_of_common {s : State} {r : Domain} (unique : Unique s) (used : r ∈ s.1)
    (extend : ∀ q : List Choice, (∀ a ∈ q, a ∈ options (project s r).1) →
      (∀ a ∈ q, ∀ b ∈ q, coherent (project s r).2 a b = true) →
      ∃ z ∈ r.1, ∀ a ∈ q, allowed s.2 (offer r z) a = true) : Model (project s r) ↔ Model s := by
  let rest := others s.1 r
  let out := project s r
  have old {d : Domain} (hd : d ∈ rest) : d ∈ s.1 ∧ d.2 ≠ r.2 := by
    simpa only [bne_iff_ne] using List.mem_filter.mp hd
  have still {d : Domain} (hd : d ∈ s.1) (different : d.2 ≠ r.2) : d ∈ rest :=
    List.mem_filter.mpr ⟨hd,bne_iff_ne.mpr different⟩
  have saved {d : Domain} (hd : d ∈ rest) : ChoicePair.restrict s.2 r d ∈ out.1 := List.mem_map_of_mem hd
  constructor
  · rintro ⟨w,domains,links⟩
    let chosen (d : Domain) := offer d (w d.2)
    let query := rest.map chosen
    have prov (d : Domain) (hd : d ∈ rest) : w d.2 ∈ d.1 := (List.mem_filter.mp (domains _ (saved hd))).1
    have available {a : Choice} (used : a ∈ query) : a ∈ options out.1 := by
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp used
      exact ChoicePair.offer_mem (saved hd) (domains _ (saved hd))
    have agrees {a b : Choice} (ha : a ∈ query) (hb : b ∈ query) : coherent out.2 a b = true := by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
      by_cases same : p.2 = q.2
      · simp [coherent,chosen,offer,same]
      · have pair := links _ (saved hp) _ (saved hq) same
        change allowed out.2 (offer p (w p.2)) (offer q (w q.2)) = true at pair
        simpa [coherent,chosen,offer,same] using pair
    obtain ⟨z,hz,supports⟩ := extend query (fun _ h => available h) (fun _ ha _ hb => agrees ha hb)
    let a := Function.update w r.2 z
    have atR : a r.2 = z := by simp [a]
    have atOther (d : Domain) (h : d.2 ≠ r.2) : a d.2 = w d.2 := Function.update_of_ne h _ _
    refine ⟨a,?_,?_⟩
    · intro d hd
      by_cases same : d.2 = r.2
      · have eq := ChoicePair.eq_of_id unique hd used same
        simpa only [eq,atR] using hz
      · rw [atOther d same]
        exact prov d (still hd same)
    · intro p hp q hq diff
      by_cases same : p.2 = r.2
      · have eq := ChoicePair.eq_of_id unique hp used same
        subst p
        rw [atR,atOther q (Ne.symm diff)]
        exact supports _ (List.mem_map_of_mem (still hq (Ne.symm diff)))
      · by_cases sameQ : q.2 = r.2
        · have eq := ChoicePair.eq_of_id unique hq used sameQ
          subst q
          rw [atOther p diff,atR,ChoicePair.allowed_symm]
          exact supports _ (List.mem_map_of_mem (still hp diff))
        · rw [atOther p same,atOther q sameQ]
          have pair := links (ChoicePair.restrict s.2 r p) (saved (still hp same))
            (ChoicePair.restrict s.2 r q) (saved (still hq sameQ)) diff
          exact ChoicePair.allowed_sublist (constrain_sublist s.2 r) pair
  · rintro ⟨w,domains,links⟩
    have bridge (d : Domain) (hd : d ∈ rest) : allowed s.2 (offer r (w r.2)) (offer d (w d.2)) = true :=
      links r used d (old hd).1 (Ne.symm (old hd).2)
    refine ⟨w,?_,?_⟩
    · intro d hd
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
      exact List.mem_filter.mpr ⟨domains p (old hp).1,List.any_eq_true.mpr ⟨w r.2,domains r used,bridge p hp⟩⟩
    · intro p hp q hq diff
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
      exact (allowed_constrain ..).mpr ⟨links u (old hu).1 v (old hv).1 diff,List.any_eq_true.mpr
        ⟨w r.2,domains r used,Bool.and_eq_true_iff.mpr ⟨bridge u hu,bridge v hv⟩⟩⟩

theorem project_exact {s : State} {r : Domain} (unique : Unique s) (used : r ∈ s.1)
    (nonempty : r.1 ≠ []) (valid : eligible s r = true) : Model (project s r) ↔ Model s := by
  have guards := Bool.and_eq_true_iff.mp valid
  have width : r.1.length ≤ 3 := of_decide_eq_true guards.1
  have noBad : bad s.2 r (project s r) = false := (Iff.of_eq (Bool.not_eq_true' _)).mp guards.2
  apply project_exact_of_common unique used
  intro query available agrees
  apply common_of_triples width nonempty
  intro a ha b hb c hc
  have good := (bad_false_iff s.2 r (project s r)).mp noBad a (available a ha) b (available b hb)
    c (available c hc) (agrees a ha b hb) (agrees a ha c hc) (agrees b hb c hc)
  obtain ⟨z,hz,tests⟩ := List.any_eq_true.mp good
  have bits := Bool.and_eq_true_iff.mp tests
  have first := Bool.and_eq_true_iff.mp bits.1
  exact ⟨z,hz,first.1,first.2,bits.2⟩

theorem advance_exact {s : State} (unique : Unique s) :
    Unique (advance s) ∧ (Model (advance s) ↔ Model s) := by
  by_cases empty : ChoicePair.emptyDomain s = true
  · simpa only [advance,empty,ite_true,iff_self,and_true] using unique
  cases chosen : pick s with
  | none => simpa [advance,empty,chosen] using unique
  | some r =>
    have live := List.mem_of_find?_eq_some chosen
    have ready : r.1 ≠ [] := fun eq => empty (List.any_eq_true.mpr ⟨r,live,by simp [eq]⟩)
    rw [advance,ite_eq_right empty,chosen]
    exact ⟨project_unique unique,project_exact unique live ready (List.find?_some chosen)⟩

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
  | none => exact ChoicePair.refute_exact (by simpa [refute,prior] using done)
  | some bit =>
    have eq : bit = b := by simpa [refute,prior] using done
    subst b
    exact attempt_exact prior

end CanonicalResidual.ProjectionWidth.ChoiceHelly

#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.common_of_triples
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.project_exact
#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.refute_exact
