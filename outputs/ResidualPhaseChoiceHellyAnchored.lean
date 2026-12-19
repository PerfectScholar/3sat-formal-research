import ResidualPhaseChoiceHellyLocal
import ResidualWideRelativeHellySupport

/-! Use Helly scans on the choices compatible with three projected anchors. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Anchored

open ChoicePair (Domain Choice Relation State offer allowed options Model Unique)
open WideRelativeCompletion.PairCompatibility

abbrev Triple := Choice × Choice × Choice
abbrev Data := (Relation × Domain) × (Relation × List Choice)

def supports (p : Relation × Domain) (z : BinaryAffine.Lit) (x : Choice) : Bool :=
  allowed p.1 (offer p.2 z) x

def distinctLink (rel : Relation) (a b : Choice) : Bool := a.1 != b.1 && allowed rel a b

def linked (rel : Relation) (t : Triple) : Bool :=
  distinctLink rel t.1 t.2.1 && distinctLink rel t.1 t.2.2 && distinctLink rel t.2.1 t.2.2

def around (rel : Relation) (t : Triple) (x : Choice) : Bool :=
  coherent rel t.1 x && coherent rel t.2.1 x && coherent rel t.2.2 x

def checkTriple (d : Data) (t : Triple) : Bool :=
  !linked d.2.1 t || Helly.scan d.1.2.1 (d.2.2.filter (around d.2.1 t)) (supports d.1)

def check (d : Data) : Bool :=
  d.2.2.all fun a => d.2.2.all fun b => d.2.2.all fun c => checkTriple d (a,b,c)

def anchored (s : State) (r : Domain) : Bool :=
  let out := project s r
  check ((s.2,r),(out.2,options out.1))

def eligible (s : State) (r : Domain) : Bool := Local.eligible s r || anchored s r
def pick (s : State) : Option Domain := s.1.find? (eligible s)
def advance (s : State) : State :=
  if ChoicePair.emptyDomain s then s else (pick s).elim s (project s)
def sweep (s : State) : State := advance^[s.1.length] s
def finish (s : State) : Option Bool := ChoicePair.decideResidual (sweep s)

set_option maxHeartbeats 2700000
set_option maxRecDepth 9000

theorem check_of_global {d : Data} (nonempty : d.1.2.1 ≠ [])
    (gate : Helly.scan d.1.2.1 d.2.2 (supports d.1) = true) : check d = true := by
  have lift := Helly.common_of_scan nonempty gate
  simp only [check,List.all_eq_true]
  intro a _ b _ c _
  have pass : Helly.scan d.1.2.1 (d.2.2.filter (around d.2.1 (a,b,c))) (supports d.1) = true :=
    Helly.scan_of_common (fun picked use => lift picked (fun x hx => (List.mem_filter.mp (use x hx)).1))
  simp [checkTriple,pass]

theorem link_of_coherent {rel : Relation} {a b : Choice} (different : a ≠ b)
    (fit : coherent rel a b = true) : distinctLink rel a b = true := by
  have ids : a.1 ≠ b.1 := by
    intro same
    exact different (Prod.ext same (by simpa [coherent,same] using fit))
  simpa [distinctLink,coherent,ids] using fit

theorem support_pair {s : State} {r : Domain} {a b : Choice}
    (available : a ∈ options (project s r).1) (fits : coherent (project s r).2 a b = true) :
    Helly.Common r.1 (supports (s.2,r)) [a,b] := by
  by_cases same : a.1 = b.1
  · have eq : a = b := Prod.ext same (by simpa [coherent,same] using fits)
    subst b
    obtain ⟨z,hz,ha⟩ := List.any_eq_true.mp (Local.projected_option.mp available).2
    refine ⟨z,hz,fun x hx => ?_⟩
    rcases List.mem_pair.mp hx with rfl | rfl <;> exact ha
  · have allowedOut : allowed (constrain s.2 r) a b = true := by simpa [coherent,same,project] using fits
    obtain ⟨z,hz,both⟩ := List.any_eq_true.mp ((allowed_constrain s.2 r a b).mp allowedOut).2
    have yes := Bool.and_eq_true_iff.mp both
    refine ⟨z,hz,fun x hx => ?_⟩
    rcases List.mem_pair.mp hx with rfl | rfl
    · exact yes.1
    · exact yes.2

private theorem common_of_anchors {d : Data} (pass : check d = true) (nonempty : d.1.2.1 ≠ [])
    (q : List Choice) (nodup : q.Nodup) (live : ∀ x ∈ q, x ∈ d.2.2)
    (coexist : ∀ x ∈ q, ∀ y ∈ q, coherent d.2.1 x y = true)
    (pairs : Helly.PairwiseSupport d.1.2.1 (supports d.1) q) :
    Helly.Common d.1.2.1 (supports d.1) q := by
  rcases q with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩
  · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨z,hz,by simp⟩
  · obtain ⟨z,hz,good⟩ := pairs a (by simp) a (by simp)
    exact ⟨z,hz,fun x hx => good x (List.mem_cons_of_mem _ hx)⟩
  · exact pairs a (by simp) b (by simp)
  · have aq : a ∈ a :: b :: c :: rest := by simp
    have bq : b ∈ a :: b :: c :: rest := by simp
    have cq : c ∈ a :: b :: c :: rest := by simp
    have ab : a ≠ b := fun e => (List.nodup_cons.mp nodup).1 (by simp [e])
    have ac : a ≠ c := fun e => (List.nodup_cons.mp nodup).1 (by simp [e])
    have bc : b ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nodup).2).1 (by simp [e])
    have triple : linked d.2.1 (a,b,c) = true := by
      simp [linked,link_of_coherent ab (coexist a aq b bq),link_of_coherent ac (coexist a aq c cq),
        link_of_coherent bc (coexist b bq c cq)]
    have tested := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pass a (live a aq)) b (live b bq)) c (live c cq)
    have scan : Helly.scan d.1.2.1 (d.2.2.filter (around d.2.1 (a,b,c))) (supports d.1) = true := by
      simpa [checkTriple,triple] using tested
    have contained (x : Choice) (hx : x ∈ a :: b :: c :: rest) :
        x ∈ d.2.2.filter (around d.2.1 (a,b,c)) :=
      List.mem_filter.mpr ⟨live x hx,by simp [around,coexist a aq x hx,coexist b bq x hx,coexist c cq x hx]⟩
    exact Helly.common_of_scan nonempty scan _ contained pairs

theorem anchored_common {s : State} {r : Domain} (nonempty : r.1 ≠ []) (pass : anchored s r = true)
    (q : List Choice) (live : ∀ a ∈ q, a ∈ options (project s r).1)
    (fit : ∀ a ∈ q, ∀ b ∈ q, coherent (project s r).2 a b = true) :
    Helly.Common r.1 (supports (s.2,r)) q := by
  have sub (a : Choice) (h : a ∈ q.dedup) : a ∈ q := List.mem_dedup.mp h
  obtain ⟨z,hz,good⟩ := common_of_anchors pass nonempty q.dedup (List.nodup_dedup _)
    (fun a ha => live a (sub a ha)) (fun a ha b hb => fit a (sub a ha) b (sub b hb))
    (fun a ha b hb => support_pair (live a (sub a ha)) (fit a (sub a ha) b (sub b hb)))
  exact ⟨z,hz,fun a ha => good a (List.mem_dedup.mpr ha)⟩

theorem anchored_project_exact {s : State} {r : Domain} (unique : Unique s) (used : r ∈ s.1)
    (nonempty : r.1 ≠ []) (pass : anchored s r = true) : Model (project s r) ↔ Model s :=
  project_exact_of_common unique used (anchored_common nonempty pass)

theorem advance_exact {s : State} (unique : Unique s) : Unique (advance s) ∧ (Model (advance s) ↔ Model s) := by
  by_cases empty : ChoicePair.emptyDomain s = true
  · simpa [advance,empty] using unique
  cases selected : pick s with
  | none => simpa [advance,empty,selected] using unique
  | some r =>
    have seen := List.mem_of_find?_eq_some selected
    have nonempty : r.1 ≠ [] := fun eq => empty (List.any_eq_true.mpr ⟨r,seen,by simp [eq]⟩)
    rw [advance,ite_eq_right empty,selected]
    refine ⟨project_unique unique,?_⟩
    rcases Bool.or_eq_true_iff.mp (List.find?_some selected : eligible s r = true) with old | strict
    · exact project_exact unique seen nonempty ((Local.eligible_eq s r) ▸ old)
    · exact anchored_project_exact unique seen nonempty strict

theorem sweep_exact {s : State} (unique : Unique s) : Unique (sweep s) ∧ (Model (sweep s) ↔ Model s) := by
  have invariant (n : Nat) : Unique (advance^[n] s) ∧ (Model (advance^[n] s) ↔ Model s) := by
    induction n with
    | zero => exact ⟨unique,Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have step := advance_exact ih.1
      exact ⟨step.1,step.2.trans ih.2⟩
  exact invariant _

theorem finish_exact {s : State} (unique : Unique s) {b : Bool} (out : finish s = some b) :
    b = true ↔ ¬ Model s :=
  (ChoicePair.residual_exact out).trans (not_congr (sweep_exact unique).2)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Anchored
