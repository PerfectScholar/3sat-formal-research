import ResidualSharedXORBinaryFeedback

/-! The finite catalog bounds saturation and admits a least closed table. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback

open Cslib.Logic.PL Cslib.Complexity ProjectionWidth
open BinaryCover (Wide)
open PrivateXORProjection (Loads factor)
open ConsequenceClosure (mem_shortWords)

def remaining (s : State) (t : CNF Nat) : CNF Nat := (catalog s).filter fun r => !t.contains r

theorem remaining_iff {s : State} {t : CNF Nat} {r : Clause Nat} :
    r ∈ remaining s t ↔ r ∈ catalog s ∧ r ∉ t := by
  simp only [remaining,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff]
  exact and_congr_right (fun _ => not_congr List.contains_iff_mem)

theorem filter_sublist_of {A : Type} {p q : A → Bool} (h : ∀ a, p a = true → q a = true)
    (xs : List A) : (xs.filter p).Sublist (xs.filter q) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    by_cases yes : p x = true
    · simpa [List.filter_cons,yes,h x yes] using ih.cons_cons x
    · by_cases other : q x = true
      · simpa [List.filter_cons,yes,other] using ih.cons x
      · simpa [List.filter_cons,yes,other] using ih

theorem step_decreases {s : State} {t : CNF Nat} (wide : Wide s.1.2) (good : Valid s t)
    (active : step (s,t) ≠ t) : (remaining s (step (s,t))).length < (remaining s t).length := by
  cases hit : first s t with
  | none => exact (active (by simp only [step,hit])).elim
  | some r =>
    have listed : r ∈ catalog s := List.mem_of_find?_eq_some hit
    have use := List.find?_some (p := fun c : Clause Nat => eligible ((s,t),c)) hit
    have missed : r ∉ t := by
      intro found
      have notYet := (Bool.and_eq_true_iff.mp use).1
      rw [List.contains_iff_mem.mpr found] at notYet
      exact Bool.false_ne_true notYet
    have before := remaining_iff.mpr ⟨listed,missed⟩
    have after := first_inserted wide good hit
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

def next (s : State) (t : CNF Nat) : CNF Nat := step (s,t)

def learned (s : State) : CNF Nat := (next s)^[(catalog s).length] (seed s)

theorem iterate_valid {s : State} {t : CNF Nat} (wide : Wide s.1.2) (good : Valid s t) (n : Nat) :
    Valid s ((next s)^[n] t) := by
  induction n with
  | zero => exact good
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_valid wide ih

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

theorem first_none {s : State} {t : CNF Nat} (wide : Wide s.1.2) (good : Valid s t)
    (fixed : step (s,t) = t) : first s t = none := by
  cases hit : first s t with
  | none => rfl
  | some r =>
    have present := first_inserted wide good hit
    rw [fixed] at present
    have use := List.find?_some (p := fun c : Clause Nat => eligible ((s,t),c)) hit
    have notYet := (Bool.and_eq_true_iff.mp use).1
    rw [List.contains_iff_mem.mpr present] at notYet
    exact (Bool.false_ne_true notYet).elim

def Closed (s : State) (t : CNF Nat) : Prop :=
  ∀ r ∈ catalog s, (∃ f ∈ s.2, ∀ a, (frame s t).eval a = true →
    PrivateXORProjection.factor f a = true → r.eval a = true) → r ∈ t

theorem learned_closed {s : State} (wide : Wide s.1.2) : Closed s (learned s) := by
  have good := learned_valid wide
  have stopped := first_none wide good (learned_fixed wide)
  intro r listed
  rintro ⟨f,hf,entails⟩
  by_contra absent
  have yes : test ((learned s,f),r) = true := by
    rw [good.exactTable]
    exact (test_exact (frame_width wide good.cap) (fun u hu => BinaryCover.alphabet_scope hf hu)
      (mem_shortWords.mp listed).2).mpr entails
  have new : (!(learned s).contains r) = true := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact fun h => absent (List.contains_iff_mem.mp h)
  have hit : eligible ((s,learned s),r) = true :=
    Bool.and_eq_true_iff.mpr ⟨new,List.any_eq_true.mpr ⟨f,hf,yes⟩⟩
  have no := List.find?_eq_none.mp stopped r listed
  simp [hit] at no

private theorem frame_of_subset {s : State} {t u : CNF Nat} (sub : t ⊆ u) (a : Nat → Bool)
    (ha : (frame s u).eval a = true) : (frame s t).eval a = true := by
  obtain ⟨plain,all⟩ := frame_eval.mp ha
  exact frame_eval.mpr ⟨plain,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp all r (sub hr)⟩

theorem step_below_closed {s : State} {t u : CNF Nat} (wide : Wide s.1.2)
    (vt : Valid s t) (vu : Valid s u) (closed : Closed s u) (sub : t ⊆ u) :
    step (s,t) ⊆ u := by
  cases chosen : first s t with
  | none => simpa only [step,chosen] using sub
  | some r =>
    have listed : r ∈ catalog s := List.mem_of_find?_eq_some chosen
    have used := List.find?_some (p := fun c : Clause Nat => eligible ((s,t),c)) chosen
    have wr := catalog_width listed
    have oldWidth := frame_width wide vt.cap
    have newWidth : Wide (r :: frame s t) := fun c hc => (List.mem_cons.mp hc).elim
      (fun eq => eq.symm ▸ wr) (oldWidth c)
    obtain ⟨f,hf,tested⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp used).2
    have key : r ∈ u := by
      apply closed r listed
      refine ⟨f,hf,fun a model hfModel => ?_⟩
      rw [vt.exactTable] at tested
      exact (test_exact oldWidth (fun clause has => BinaryCover.alphabet_scope hf has)
        (mem_shortWords.mp listed).2).mp tested a (frame_of_subset sub a model) hfModel
    have expanded : step (s,t) = BinaryAffine.summary (r::frame s t) (BinaryCover.alphabet s) := by
      simp only [step,chosen]
      calc
        update ((BinaryCover.alphabet s,t),r) =
            update ((BinaryCover.alphabet s,BinaryAffine.summary (frame s t) (BinaryCover.alphabet s)),r) :=
          congrArg (fun tbl => update ((BinaryCover.alphabet s,tbl),r)) vt.exactTable
        _ = _ := update_summary oldWidth wr (fun l hl => alphabet_flip ((mem_shortWords.mp listed).2 hl))
    intro c hc
    have result := (summary_mem newWidth).mp (expanded ▸ hc)
    rw [vu.exactTable]
    refine (summary_mem (frame_width wide vu.cap)).mpr ⟨result.1,fun a ha => result.2 a ?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨(CNF.eval_eq_true_iff ..).mp (frame_eval.mp ha).2 _ key,
      frame_of_subset sub a ha⟩

theorem learned_least {s : State} {u : CNF Nat} (wide : Wide s.1.2)
    (vu : Valid s u) (closed : Closed s u) : learned s ⊆ u := by
  have seedBelow : seed s ⊆ u := by
    intro r used
    have facts := (summary_mem wide).mp used
    rw [vu.exactTable]
    exact (summary_mem (frame_width wide vu.cap)).mpr ⟨facts.1,fun a ha => facts.2 a (frame_eval.mp ha).1⟩
  have all (n : Nat) : (next s)^[n] (seed s) ⊆ u := by
    induction n with
    | zero => exact seedBelow
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_below_closed wide (iterate_valid wide (seed_valid wide) n) vu closed ih
  exact all _

def install (p : State × CNF Nat) : State := ((p.1.1.1,frame p.1 p.2),p.1.2)

def recast (p : State × CNF Nat) : State := ((p.1.1.1,frame p.1 p.2),BinaryCover.applyTable (p.1.2,p.2))

theorem installed_exact {s : State} {t : CNF Nat} (good : Valid s t) (a : Nat → Bool) :
    Holds (install (s,t)) a ↔ Holds s a := by
  change (s.1.1.Holds a ∧ (frame s t).eval a = true) ∧ _ ↔ _
  constructor
  · rintro ⟨⟨core,plain⟩,factors⟩
    exact ⟨⟨core,(frame_eval.mp plain).1⟩,factors⟩
  · intro h
    exact ⟨⟨h.1.1,frame_eval.mpr ⟨h.1.2,good.sound a h⟩⟩,h.2⟩

theorem recast_exact {s : State} {t : CNF Nat} (wide : Wide s.1.2) (good : Valid s t) (a : Nat → Bool) :
    Holds (recast (s,t)) a ↔ Holds s a := by
  have eq : recast (s,t) = BinaryCover.compact (install (s,t)) := by
    change ((s.1.1,frame s t),BinaryCover.applyTable (s.2,t)) =
      ((s.1.1,frame s t),BinaryCover.applyTable (s.2,BinaryAffine.summary (frame s t) (BinaryCover.alphabet s)))
    exact congrArg (fun tbl => ((s.1.1,frame s t),BinaryCover.applyTable (s.2,tbl))) good.exactTable
  rw [eq]
  exact (BinaryCover.compact_exact (frame_width wide good.cap) a).trans (installed_exact good a)

def decideAt (p : State × CNF Nat) : Option Bool :=
  if p.2.contains [] then some false else
    match Binary.solve (recast p) with
    | some b => some b
    | none => BinaryCover.solve p.1

theorem decideAt_exact {s : State} {t : CNF Nat} {b : Bool} (wide : Wide s.1.2)
    (good : Valid s t) (found : decideAt (s,t) = some b) : b = true ↔ Satisfiable s := by
  by_cases h : t.contains [] = true
  · have eq : false = b := Option.some.inj (by simpa only [decideAt,ite_eq_left h] using found)
    subst b
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨a,model⟩
    exact Bool.false_ne_true ((CNF.eval_eq_true_iff ..).mp (good.sound a model) [] (List.contains_iff_mem.mp h))
  · cases got : Binary.solve (recast (s,t)) with
    | none => exact BinaryCover.solve_exact (by simpa only [decideAt,ite_eq_right h,got] using found)
    | some v =>
      have got' : Binary.solve (recast (s,t)) = some b := by
        simpa only [decideAt,ite_eq_right h,got] using found
      exact (Binary.solve_exact got').trans (exists_congr (recast_exact wide good))

def solve (s : State) : Option Bool :=
  if BinaryCover.wideCheck s.1.2 then decideAt (s,learned s) else BinaryCover.solve s

theorem solve_exact {s : State} {b : Bool} (found : solve s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases h : BinaryCover.wideCheck s.1.2 = true
  · have wide := (BinaryCover.wideCheck_exact _).mp h
    exact decideAt_exact wide (learned_valid wide) (by simpa [solve,h] using found)
  · exact BinaryCover.solve_exact (by simpa [solve,h] using found)

end CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback
