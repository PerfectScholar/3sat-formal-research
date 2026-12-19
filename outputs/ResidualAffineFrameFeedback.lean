import ResidualAffineFrameConsequences

/-! Feed binary affine consequences into the existing conditioned projection. -/
namespace CanonicalResidual.AffineFrameFeedback

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineBinaryAbsorption (binary frame solveBinary solveBinary_exact counter proves keep prune prune_exact)
open AffineFrameConsequences (hull hull_scope hull_narrow hull_holds hull_iff)
open AffineClauseVolume (Satisfiable)

def enrich (s : State) : State := (s.1 ++ hull (frame s).2,s.2)

private theorem binary_frame (s : State) : ∀ r ∈ (frame s).2, r.length ≤ 2 :=
  fun _ hr => decide_eq_true_eq.mp (List.mem_filter.mp hr).2

private theorem frame_eq {s : State} (small : ∀ r ∈ s.2, r.length ≤ 2) : (frame s).2 = s.2 :=
  List.filter_eq_self.mpr fun r hr => decide_eq_true (small r hr)

private theorem frame_eval {s : State} {a : Nat → Bool} (model : s.2.eval a = true) :
    (frame s).2.eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1

private theorem holds_append (e g : XORSAT.System) (a : Nat → Bool) :
    (e ++ g).Holds a ↔ e.Holds a ∧ g.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_append]

theorem enrich_exact (s : State) (a : Nat → Bool) :
    (enrich s).1.Holds a ∧ (enrich s).2.eval a = true ↔ s.1.Holds a ∧ s.2.eval a = true := by
  change (s.1 ++ hull (frame s).2).Holds a ∧ s.2.eval a = true ↔ _
  rw [holds_append]
  exact ⟨fun ⟨⟨affine,_⟩,ordinary⟩ => ⟨affine,ordinary⟩,
    fun ⟨affine,ordinary⟩ => ⟨⟨affine,hull_holds (binary_frame s) (frame_eval ordinary)⟩,ordinary⟩⟩

private abbrev project (s : State) : XORSAT.System := (AffineAbsorption.project (s,[])).1

private theorem extend_exact (s : State) (a : Nat → Bool) :
    (project s).Holds a ↔ ∃ b, s.1.Holds b ∧ ∀ v ∈ s.2.vars, b v = a v := by
  let hs := AffineAbsorption.hidden (s,[])
  change (AffineRows.project s.1 hs).Holds a ↔ _
  rw [AffineRows.project_exact]
  constructor
  · rintro ⟨b,agrees,model⟩
    exact ⟨b,model,fun v hv => agrees v (by simp [hs,AffineAbsorption.hidden,hv])⟩
  · rintro ⟨b,model,visible⟩
    let lift (v : Nat) := if v ∈ hs then b v else a v
    refine ⟨lift,fun v notHidden => ite_eq_right notHidden,?_⟩
    intro e he
    have values : e.vars.map lift = e.vars.map b := by
      apply List.map_congr_left
      intro v hv
      by_cases erased : v ∈ hs
      · simp [lift,erased]
      · have live := XORSAT.mem_labels.mpr ⟨e,he,hv⟩
        have read : v ∈ s.2.vars := by simpa [hs,AffineAbsorption.hidden,live] using erased
        exact (ite_eq_right erased).trans (visible v read).symm
    change (e.vars.map lift).sum = e.rhs
    rw [values]
    exact model e he

theorem project_append_exact (s : State) (g : XORSAT.System)
    (scope : ∀ e ∈ g, e.vars ⊆ s.2.vars) (a : Nat → Bool) :
    (project (s.1 ++ g,s.2)).Holds a ↔ (project s).Holds a ∧ g.Holds a := by
  have transport {b : Nat → Bool} (same : ∀ v ∈ s.2.vars, b v = a v) : g.Holds b ↔ g.Holds a := by
    have equal : ∀ e ∈ g, e.vars.map b = e.vars.map a :=
      fun e he => List.map_congr_left fun v hv => same v (scope e he hv)
    simp only [AffineSystem.Holds,AffineEquation.Holds]
    exact forall_congr' fun e => forall_congr' fun he => by rw [equal e he]
  rw [extend_exact,extend_exact]
  constructor
  · rintro ⟨b,both,agree⟩
    obtain ⟨base,extra⟩ := (holds_append _ _ b).mp both
    exact ⟨⟨b,base,agree⟩,(transport agree).mp extra⟩
  · rintro ⟨⟨b,base,agree⟩,extra⟩
    exact ⟨b,(holds_append _ _ b).mpr ⟨base,(transport agree).mpr extra⟩,agree⟩

private theorem recognized {s : State} (small : ∀ r ∈ s.2, r.length ≤ 2) :
    (solveBinary s).isSome = true ↔ ∃ g, AffineWidthTwo.Narrow g ∧ AffineWidthTwo.Equivalent (project s) g := by
  have yes : s.2.all binary = true := List.all_eq_true.mpr fun r hr => decide_eq_true (small r hr)
  rw [← AffineWidthTwo.replace_complete]
  change (if s.2.all binary then (AffineWidthTwo.replace (project s)).map _ else none).isSome = true ↔ _
  simp [yes]

private theorem defined_width {s : State} {b : Bool} (hit : solveBinary s = some b) :
    ∀ r ∈ s.2, r.length ≤ 2 := by
  cases h : s.2.all binary
  · simp [solveBinary,h] at hit
  · exact fun r hr => decide_eq_true_eq.mp (List.all_eq_true.mp h r hr)

theorem enrich_recognizes {s : State} {g : XORSAT.System}
    (small : ∀ r ∈ s.2, r.length ≤ 2) (part : g ⊆ hull s.2)
    (recognition : (solveBinary (s.1 ++ g,s.2)).isSome = true) :
    (solveBinary (enrich s)).isSome = true := by
  obtain ⟨p,narrow,models⟩ := (recognized (s := (s.1 ++ g,s.2)) small).mp recognition
  let h := hull s.2
  have hScope : ∀ e ∈ h, e.vars ⊆ s.2.vars := fun _ => hull_scope s.2
  have gScope : ∀ e ∈ g, e.vars ⊆ s.2.vars := fun e he => hScope e (part he)
  apply (recognized (s := enrich s) small).mpr
  refine ⟨p ++ h,fun e he => (List.mem_append.mp he).elim (narrow e) (hull_narrow s.2 e),fun a => ?_⟩
  change (project (s.1 ++ hull (frame s).2,s.2)).Holds a ↔ (p ++ h).Holds a
  rw [frame_eq small,project_append_exact s h hScope,holds_append,← models a,
    project_append_exact s g gScope]
  exact ⟨fun ⟨base,summary⟩ => ⟨⟨base,fun e he => summary e (part he)⟩,summary⟩,
    fun ⟨⟨base,_⟩,summary⟩ => ⟨base,summary⟩⟩

theorem narrow_summary_maximal {s : State} {g : XORSAT.System}
    (small : ∀ r ∈ s.2, r.length ≤ 2) (narrow : AffineWidthTwo.Narrow g)
    (scope : ∀ e ∈ g, e.vars ⊆ s.2.vars)
    (sound : ∀ a, s.2.eval a = true → g.Holds a)
    (recognition : (solveBinary (s.1 ++ g,s.2)).isSome = true) :
    (solveBinary (enrich s)).isSome = true :=
  enrich_recognizes small (fun e he => (hull_iff small e).mpr
    ⟨narrow e he,scope e he,fun a model => sound a model e he⟩) recognition

theorem enrich_retains {s : State} {b : Bool} (hit : solveBinary s = some b) :
    solveBinary (enrich s) = some b := by
  have existsAnswer : (solveBinary (enrich s)).isSome = true :=
    enrich_recognizes (defined_width hit) (g := []) (by simp) (by simp [hit])
  obtain ⟨c,next⟩ := Option.isSome_iff_exists.mp existsAnswer
  have sameSAT : Satisfiable (enrich s) ↔ Satisfiable s := exists_congr (enrich_exact s)
  have agrees : c = true ↔ b = true :=
    (solveBinary_exact next).trans (sameSAT.trans (solveBinary_exact hit).symm)
  rw [next,Bool.eq_iff_iff.mpr agrees]

private theorem counter_enrich (s : State) (r : Clause Nat) :
    counter (frame (enrich s)) r = enrich (counter (frame s) r) := by
  have unchanged : (frame (counter (frame s) r)).2 = (frame s).2 := frame_eq (binary_frame s)
  simp only [enrich,counter,frame] at unchanged ⊢
  rw [unchanged,List.append_assoc]

theorem proofs_retained {s : State} {r : Clause Nat} (hit : proves (frame s) r = true) :
    proves (frame (enrich s)) r = true := by
  unfold proves at hit ⊢
  rw [counter_enrich]
  exact decide_eq_true (enrich_retains (decide_eq_true_eq.mp hit))

def decideCNF (f : CNF Nat) : Option Bool :=
  solveBinary (prune (enrich (AffineAbsorption.reduce (f,[]))))

theorem decideCNF_exact {f : CNF Nat} {b : Bool} (hit : decideCNF f = some b) :
    b = true ↔ f.Satisfiable := by
  let s := AffineAbsorption.reduce (f,[])
  change solveBinary (prune (enrich s)) = some b at hit
  have exactness : Satisfiable (prune (enrich s)) ↔ Satisfiable (enrich s) := by
    unfold Satisfiable
    exact exists_congr fun a => and_congr_right (prune_exact (enrich s) a)
  have start : Satisfiable s ↔ f.Satisfiable := by
    simpa [s,Satisfiable] using AffineAbsorption.reduce_context (f,[]) [] (by
      intro v hv
      simp [CNF.mem_vars] at hv)
  exact (solveBinary_exact hit).trans (exactness.trans ((exists_congr (enrich_exact s)).trans start))

theorem decideCNF_retains {f : CNF Nat} {b : Bool} (hit : AffineBinaryAbsorption.decideCNF f = some b) :
    decideCNF f = some b := by
  let s := AffineAbsorption.reduce (f,[])
  change solveBinary (prune s) = some b at hit
  have oldWidth := defined_width hit
  have wide_bad (r : Clause Nat) (hr : r ∈ s.2) (wide : binary r = false) : proves (frame s) r = true := by
    cases found : proves (frame s) r
    · have used : r ∈ (prune s).2 := List.mem_filter.mpr ⟨hr, by simp [keep,wide,found]⟩
      have accepted : binary r = true := decide_eq_true (oldWidth r used)
      simp [wide] at accepted
    · rfl
  have oldFrame : (prune s).2 = (frame s).2 := by
    apply List.filter_congr
    intro r hr
    cases width : binary r
    · simp [keep,width,wide_bad r hr width]
    · simp [keep,width]
  have newFrame : (prune (enrich s)).2 = (frame s).2 := by
    apply List.filter_congr
    intro r hr
    cases width : binary r
    · simp [keep,width,proofs_retained (wide_bad r hr width)]
    · simp [keep,width]
  have fill : prune (enrich s) = enrich (prune s) := by
    apply Prod.ext
    · change s.1 ++ hull (frame s).2 = s.1 ++ hull (frame (prune s)).2
      rw [frame_eq oldWidth,oldFrame]
    · exact newFrame.trans oldFrame.symm
  change solveBinary (prune (enrich s)) = some b
  rw [fill]
  exact enrich_retains hit

end CanonicalResidual.AffineFrameFeedback
