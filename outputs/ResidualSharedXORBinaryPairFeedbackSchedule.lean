import ResidualSharedXORBinaryPairFeedback

namespace CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs

open Cslib.Logic.PL ProjectionWidth
open BinaryCover (Wide)
open PrivateXORProjection (Loads)

def next (s : State) (t : CNF Nat) : CNF Nat := step (s,t)

def learned (s : State) : CNF Nat := (next s)^[(catalog s).length] (seed s)

theorem iterate_valid {s : State} {t : CNF Nat} (wide : Wide s.1.2) (good : Valid s t) (n : Nat) :
    Valid s ((next s)^[n] t) := by
  induction n with
  | zero => exact good
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_valid wide ih

theorem step_decreases {s : State} {t : CNF Nat} (wide : Wide s.1.2) (good : Valid s t)
    (active : step (s,t) ≠ t) : (remaining s (step (s,t))).length < (remaining s t).length := by
  cases hit : pick s t with
  | none => exact (active (by simp only [step,hit])).elim
  | some r =>
    have data := picked_data hit
    have fresh := ((eligible_exact wide good data.1).mp data.2).1
    have before : r ∈ remaining s t := remaining_iff.mpr ⟨data.1,fresh⟩
    have after := picked_inserted wide good hit
    have sub : (remaining s (step (s,t))).Sublist (remaining s t) := by
      apply filter_sublist_of
      intro c missing
      rw [Bool.not_eq_true',Bool.eq_false_iff] at missing ⊢
      exact fun present => missing (List.contains_iff_mem.mpr
        (step_contains wide good (List.contains_iff_mem.mp present)))
    by_contra no
    have same := sub.eq_of_length_le (Nat.le_of_not_gt no)
    rw [← same] at before
    exact (remaining_iff.mp before).2 after

private theorem fixed_after {s : State} (wide : Wide s.1.2) (n : Nat) (t : CNF Nat)
    (good : Valid s t) (budget : (remaining s t).length ≤ n) :
    next s ((next s)^[n] t) = (next s)^[n] t := by
  induction n generalizing t with
  | zero =>
    by_contra changed
    have lt := step_decreases wide good changed
    omega
  | succ n ih =>
    by_cases same : next s t = t
    · rw [Function.iterate_fixed same]
      exact same
    · rw [Function.iterate_succ_apply]
      exact ih (next s t) (step_valid wide good)
        (Nat.lt_succ_iff.mp ((step_decreases wide good same).trans_le budget))

theorem learned_valid {s : State} (wide : Wide s.1.2) : Valid s (learned s) :=
  iterate_valid wide (seed_valid wide) _

theorem learned_fixed {s : State} (wide : Wide s.1.2) :
    step (s,learned s) = learned s :=
  fixed_after wide _ _ (seed_valid wide) (List.length_filter_le ..)

theorem pick_none {s : State} {t : CNF Nat} (wide : Wide s.1.2) (good : Valid s t)
    (fixed : step (s,t) = t) : pick s t = none := by
  cases hit : pick s t with
  | none => rfl
  | some r =>
    have data := picked_data hit
    have seen := picked_inserted wide good hit
    rw [fixed] at seen
    exact (((eligible_exact wide good data.1).mp data.2).1 seen).elim

def Closed (s : State) (t : CNF Nat) : Prop :=
  ∀ r ∈ catalog s, (∃ f ∈ s.2, ∃ g ∈ s.2, ∀ a, (frame s t).eval a = true →
    PrivateXORProjection.factor f a = true → PrivateXORProjection.factor g a = true →
    r.eval a = true) → r ∈ t

theorem learned_closed {s : State} (wide : Wide s.1.2) : Closed s (learned s) := by
  have good := learned_valid wide
  have stopped := pick_none wide good (learned_fixed wide)
  intro r listed law
  by_contra absent
  have fires := (eligible_exact wide good listed).mpr ⟨absent,law⟩
  exact List.find?_eq_none.mp stopped r listed fires

private theorem frame_mono {s : State} {t u : CNF Nat} (sub : t ⊆ u) (a : Nat → Bool)
    (ha : (frame s u).eval a = true) : (frame s t).eval a = true := by
  obtain ⟨plain,all⟩ := frame_eval.mp ha
  exact frame_eval.mpr ⟨plain,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp all r (sub hr)⟩

theorem step_below_closed {s : State} {t u : CNF Nat} (wide : Wide s.1.2)
    (vt : Valid s t) (vu : Valid s u) (closed : Closed s u) (sub : t ⊆ u) :
    step (s,t) ⊆ u := by
  cases chosen : pick s t with
  | none => simpa only [step,chosen] using sub
  | some r =>
    have data := picked_data chosen
    obtain ⟨_,f,hf,g,hg,proved⟩ := (eligible_exact wide vt data.1).mp data.2
    have key : r ∈ u := closed r data.1 ⟨f,hf,g,hg,fun a model => proved a (frame_mono sub a model)⟩
    have wider : Wide (r::frame s t) := fun c hc => (List.mem_cons.mp hc).elim
      (fun eq => eq.symm ▸ catalog_width data.1) (frame_width wide vt.cap c)
    intro c hc
    simp only [step,chosen] at hc
    rw [inserted_table wide vt data.1] at hc
    have seen := (summary_mem wider).mp hc
    rw [vu.exactTable]
    refine (summary_mem (frame_width wide vu.cap)).mpr ⟨seen.1,fun a ha => seen.2 a ?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨(CNF.eval_eq_true_iff ..).mp (frame_eval.mp ha).2 _ key,frame_mono sub a ha⟩

theorem learned_least {s : State} {u : CNF Nat} (wide : Wide s.1.2)
    (vu : Valid s u) (closed : Closed s u) : learned s ⊆ u := by
  have seedBelow : seed s ⊆ u := by
    intro r used
    have facts := (summary_mem wide).mp used
    rw [vu.exactTable]
    exact (summary_mem (frame_width wide vu.cap)).mpr ⟨facts.1,fun a ha => facts.2 a (frame_eval.mp ha).1⟩
  have below (n : Nat) : (next s)^[n] (seed s) ⊆ u := by
    induction n with
    | zero => exact seedBelow
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_below_closed wide (iterate_valid wide (seed_valid wide) n) vu closed ih
  exact below _

theorem contains_single_feedback {s : State} (wide : Wide s.1.2) :
    BinaryFeedback.learned s ⊆ learned s := by
  apply BinaryFeedback.learned_least wide (learned_valid wide)
  intro r listed
  rintro ⟨f,hf,proved⟩
  exact learned_closed wide r listed ⟨f,hf,f,hf,fun a frame holds _ => proved a frame holds⟩

def solve (s : State) : Option Bool :=
  if BinaryCover.wideCheck s.1.2 then
    match BinaryFeedback.decideAt (s,learned s) with
    | some b => some b
    | none => BinaryFeedback.solve s
  else BinaryFeedback.solve s

theorem solve_exact {s : State} {b : Bool} (found : solve s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases allowed : BinaryCover.wideCheck s.1.2 = true
  · cases tested : BinaryFeedback.decideAt (s,learned s) with
    | none => exact BinaryFeedback.solve_exact (by simpa [solve,allowed,tested] using found)
    | some answer =>
      have wide := (BinaryCover.wideCheck_exact _).mp allowed
      have computed : BinaryFeedback.decideAt (s,learned s) = some b := by
        simpa [solve,allowed,tested] using found
      exact BinaryFeedback.decideAt_exact wide (learned_valid wide) computed
  · exact BinaryFeedback.solve_exact (by simpa [solve,allowed] using found)

end CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs
