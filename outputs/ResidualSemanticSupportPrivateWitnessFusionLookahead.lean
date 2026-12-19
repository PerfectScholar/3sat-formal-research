import ResidualSemanticSupportPrivateWitnessFusionForecastEntry

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Forecast.Lookahead

open Join (Satisfiable)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500

abbrev Priced := Job × Nat
abbrev Checked := Priced × State

def terminal (ts : State) : Option Bool := Join.solve (eraseKeys ts)

def continues (cap : Nat) (ts : State) : Bool :=
  (terminal ts).isSome || (affordable cap ts).isSome

theorem continues_exact {cap : Nat} {ts : State} :
    continues cap ts = true ↔
      (∃ b, terminal ts = some b) ∨ ∃ p ∈ offers ts, scoredBits ts p ≤ cap := by
  simp only [continues,Bool.or_eq_true,Option.isSome_iff_exists]
  constructor
  · rintro (done | ⟨p,chosen⟩)
    · exact Or.inl done
    · exact Or.inr ⟨p,(affordable_spec chosen).1,(affordable_spec chosen).2.1⟩
  · rintro (done | ⟨p,listed,fits⟩)
    · exact Or.inl done
    · exact Or.inr (Option.isSome_iff_exists.mp (affordable_complete listed fits))

private theorem ordered_one (ts : State) (p : Job) : ordered ts [p] = [p] := by
  by_cases h : delta ts p ≤ 0 <;> simp [ordered,h]

theorem realize_one {ts out : State} {p : Job} (hit : Tagged.attempt ts [p] = some out) :
    Keyed ts ∧ out = replace ts p := by
  obtain ⟨ready,rfl⟩ := attempt_eq hit
  rw [ordered_one]
  exact ⟨ready.1,rfl⟩

theorem realize_one_complete {ts : State} {p : Job} (keyed : Keyed ts) (h : p ∈ offers ts) :
    Tagged.attempt ts [p] = some (replace ts p) := by
  have a := attempt_complete (singleton_ready keyed h)
  rw [ordered_one] at a
  exact a

def admitted (cap : Nat) (ts : State) : List Priced :=
  (prices ts).filter fun p => decide (p.2 ≤ cap)

def check (cap : Nat) (ts : State) (p : Priced) : Option Checked :=
  (Tagged.attempt ts [p.1]).bind fun out => if continues cap out then some (p,out) else none

def survivors (cap : Nat) (ts : State) : List Checked :=
  (admitted cap ts).filterMap (check cap ts)

def select (cap : Nat) (ts : State) : Option Checked :=
  Peak.least (fun x => x.1.2) (survivors cap ts)

theorem survivor_spec {cap : Nat} {ts : State} {p : Job} {out : State} {cost : Nat}
    (h : ((p,cost),out) ∈ survivors cap ts) :
    p ∈ offers ts ∧ cost = scoredBits ts p ∧ cost ≤ cap ∧ Tagged.attempt ts [p] = some out ∧
      out = replace ts p ∧ continues cap out = true := by
  obtain ⟨x,listed,worked⟩ := List.mem_filterMap.mp h
  obtain ⟨quoted,fits⟩ := List.mem_filter.mp listed
  obtain ⟨q,edge,rfl⟩ := List.mem_map.mp quoted
  obtain ⟨next,realized,picked⟩ := Option.bind_eq_some_iff.mp worked
  by_cases live : continues cap next = true
  · have eq : ((q,scoredBits ts q),next) = ((p,cost),out) := by simpa [live] using picked
    cases eq
    exact ⟨edge,rfl,of_decide_eq_true fits,realized,(realize_one realized).2,live⟩
  · simp [live] at picked

theorem survivor_complete {cap : Nat} {ts : State} {p : Job} (keyed : Keyed ts)
    (listed : p ∈ offers ts) (fits : scoredBits ts p ≤ cap)
    (next : continues cap (replace ts p) = true) :
    ((p,scoredBits ts p),replace ts p) ∈ survivors cap ts := by
  refine List.mem_filterMap.mpr ⟨(p,scoredBits ts p),?_,?_⟩
  · exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p,listed,rfl⟩,decide_eq_true fits⟩
  · simp [check,realize_one_complete keyed listed,next]

theorem select_survivor {cap : Nat} {ts : State} {x : Checked} (h : select cap ts = some x) :
    x ∈ survivors cap ts := (Peak.least_spec h).1

theorem select_min {cap : Nat} {ts : State} {x : Checked} (h : select cap ts = some x) :
    ∀ y ∈ survivors cap ts, x.1.2 ≤ y.1.2 := (Peak.least_spec h).2

theorem select_exists {cap : Nat} {ts : State} (keyed : Keyed ts) :
    (select cap ts).isSome = true ↔ ∃ p ∈ offers ts, scoredBits ts p ≤ cap ∧
      continues cap (replace ts p) = true := by
  constructor
  · intro present
    obtain ⟨⟨⟨p,cost⟩,out⟩,chosen⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨h,eq,small,_,rfl,live⟩ := survivor_spec (select_survivor chosen)
    exact ⟨p,h,eq ▸ small,live⟩
  · rintro ⟨p,listed,fits,next⟩
    exact Peak.least_total (List.ne_nil_of_mem (survivor_complete keyed listed fits next))

inductive DecidingRun (cap : Nat) : State → Bool → Prop where
  | terminal {ts b} : bits ts ≤ cap → terminal ts = some b → DecidingRun cap ts b
  | fusion {ts p b} : bits ts ≤ cap → p ∈ offers ts →
      DecidingRun cap (replace ts p) b → DecidingRun cap ts b

theorem deciding_run_head {cap : Nat} {ts : State} {b : Bool} (h : DecidingRun cap ts b) :
    bits ts ≤ cap := by cases h <;> assumption

theorem deciding_run_exact {cap : Nat} {ts : State} {b : Bool}
    (keyed : Keyed ts) (h : DecidingRun cap ts b) : b = true ↔ Satisfiable (eraseKeys ts) := by
  induction h with
  | terminal _ hit => exact Join.solve_exact hit
  | fusion _ live _ ih =>
    exact (ih (keyed_replace keyed _)).trans (replace_exact keyed (offered_live live))

theorem deciding_run_continues {cap : Nat} {ts : State} {b : Bool}
    (h : DecidingRun cap ts b) : continues cap ts = true := by
  apply continues_exact.mpr
  cases h with
  | terminal _ hit => exact Or.inl ⟨_,hit⟩
  | fusion _ live tail =>
    exact Or.inr ⟨_,live,(scored_bits_exact ..).symm ▸ deciding_run_head tail⟩

theorem no_deciding_run {cap : Nat} {ts : State}
    (keyed : Keyed ts) (undecided : terminal ts = none) (empty : select cap ts = none) :
    ∀ b, ¬ DecidingRun cap ts b := by
  intro b route
  cases route with
  | terminal _ hit => simp [undecided] at hit
  | fusion _ live tail =>
    have small := deciding_run_head tail
    have next := deciding_run_continues tail
    have possible := (select_exists keyed).mpr ⟨_,live,(scored_bits_exact ..).symm ▸ small,next⟩
    simp [empty] at possible

theorem dead_successor {cap : Nat} {ts : State}
    (dead : continues cap ts = false) : ∀ b, ¬ DecidingRun cap ts b := by
  intro b h
  have yes := deciding_run_continues h
  simp [dead] at yes

def advance (cap : Nat) (ts : State) : State :=
  if (terminal ts).isSome then ts else ((select cap ts).map Prod.snd).getD ts

theorem advance_exact (cap : Nat) (ts : State) :
    Satisfiable (eraseKeys (advance cap ts)) ↔ Satisfiable (eraseKeys ts) := by
  by_cases done : (terminal ts).isSome = true
  · simp [advance,done]
  · cases hit : select cap ts with
    | none => simp [advance,done,hit]
    | some x =>
      rcases x with ⟨⟨p,cost⟩,out⟩
      simpa [advance,done,hit] using attempt_exact (survivor_spec (select_survivor hit)).2.2.2.1

theorem advance_bound (cap : Nat) (ts : State) : bits (advance cap ts) ≤ max cap (bits ts) := by
  by_cases done : (terminal ts).isSome = true
  · simp [advance,done]
  · cases hit : select cap ts with
    | none => simp [advance,done,hit]
    | some x =>
      rcases x with ⟨⟨p,cost⟩,out⟩
      obtain ⟨_,eq,small,_,rfl,_⟩ := survivor_spec (select_survivor hit)
      rw [eq,scored_bits_exact] at small
      simpa [advance,done,hit] using small.trans (Nat.le_max_left cap (bits ts))

theorem advance_shortens_if_changed {cap : Nat} {ts : State} (changed : advance cap ts ≠ ts) :
    (advance cap ts).length < ts.length := by
  by_cases done : (terminal ts).isSome = true
  · exact (changed (by simp [advance,done])).elim
  · cases hit : select cap ts with
    | none => exact (changed (by simp [advance,done,hit])).elim
    | some x =>
      rcases x with ⟨⟨p,cost⟩,out⟩
      obtain ⟨live,_,_,attempted,rfl,_⟩ := survivor_spec (select_survivor hit)
      have h := replace_length (realize_one attempted).1 (offered_live live)
      have output : advance cap ts = replace ts p := by simp [advance,done,hit]
      rw [output]
      omega

theorem advance_keyed {cap : Nat} {ts : State} (keyed : Keyed ts) :
    Keyed (advance cap ts) := by
  by_cases done : (terminal ts).isSome = true
  · simpa [advance,done] using keyed
  · cases hit : select cap ts with
    | none => simpa [advance,done,hit] using keyed
    | some x =>
      rcases x with ⟨⟨p,cost⟩,out⟩
      obtain ⟨_,_,_,_,rfl,_⟩ := survivor_spec (select_survivor hit)
      simpa [advance,done,hit] using keyed_replace keyed p

def runWithin (cap : Nat) (ts : State) : State := (advance cap)^[ts.length] ts

theorem iterates_bound (cap : Nat) (ts : State) (n : Nat) :
    bits ((advance cap)^[n] ts) ≤ max cap (bits ts) := by
  induction n with
  | zero => exact Nat.le_max_right ..
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (advance_bound _ _).trans (max_le (Nat.le_max_left ..) ih)

theorem run_within_exact (cap : Nat) (ts : State) :
    Satisfiable (eraseKeys (runWithin cap ts)) ↔ Satisfiable (eraseKeys ts) := by
  have exactAt (n : Nat) : Satisfiable (eraseKeys ((advance cap)^[n] ts)) ↔ Satisfiable (eraseKeys ts) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',advance_exact,ih]
  exact exactAt _

theorem run_within_fixed (cap : Nat) (ts : State) :
    advance cap (runWithin cap ts) = runWithin cap ts := by
  have onceFixed {t : State} (stable : advance cap t = t) (n : Nat) :
      (advance cap)^[n] t = t := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,stable]
  have enoughSteps (n : Nat) (t : State) (enough : t.length ≤ n) :
      advance cap ((advance cap)^[n] t) = (advance cap)^[n] t := by
    induction n generalizing t with
    | zero =>
      change advance cap t = t
      by_contra changed
      have shorter := advance_shortens_if_changed changed
      omega
    | succ n ih =>
      by_cases stable : advance cap t = t
      · rw [onceFixed stable,stable]
      · have shorter := advance_shortens_if_changed stable
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact enoughSteps ts.length ts (Nat.le_refl _)

theorem fixed_no_deciding_run {cap : Nat} {ts : State} (keyed : Keyed ts)
    (undecided : terminal (runWithin cap ts) = none) : ∀ b, ¬ DecidingRun cap (runWithin cap ts) b := by
  let out := runWithin cap ts
  have keys (n : Nat) : Keyed ((advance cap)^[n] ts) := by
    induction n with
    | zero => exact keyed
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact advance_keyed ih
  have empty : select cap out = none := by
    cases h : select cap out with
    | none => rfl
    | some x =>
      rcases x with ⟨⟨p,cost⟩,next⟩
      obtain ⟨live,_,_,attempted,rfl,_⟩ := survivor_spec (select_survivor h)
      have shorten := replace_length (realize_one attempted).1 (offered_live live)
      have stable : advance cap out = out := run_within_fixed cap ts
      have atRoot : replace out p = out := by simpa [advance,show terminal out = none from undecided,h] using stable
      rw [atRoot] at shorten
      omega
  exact no_deciding_run (keys _) undecided empty

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Forecast.Lookahead
