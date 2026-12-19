import ResidualSemanticSupportPrivateWitnessFusionForecastNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Forecast

open Join (Satisfiable)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500

def offers (ts : State) : List Job := (proposals ts).filter candidate

theorem offered_live {ts : State} {p : Job} (h : p ∈ offers ts) : Live ts p := by
  obtain ⟨listed,eligible⟩ := List.mem_filter.mp h
  obtain ⟨l,r⟩ := mem_proposals.mp listed
  have lt : p.1.2 < p.2.2 := by
    simp only [candidate,Bool.and_eq_true,decide_eq_true_eq] at eligible
    exact eligible.1
  exact ⟨l,r,Nat.ne_of_lt lt⟩

theorem singleton_ready {ts : State} {p : Job} (keyed : Keyed ts) (h : p ∈ offers ts) :
    Ready ts ts [p] := by
  refine ⟨keyed,by simp,?_⟩
  intro q live
  have eq : q = p := by simpa using live
  subst q
  exact ⟨offered_live h,rfl⟩

private theorem run_delta {root ts : State} {ps : List Job} (h : Ready root ts ps) :
    (bits (run ts ps) : Int) = (bits ts : Int) + (ps.map (delta root)).sum := by
  induction ps generalizing ts with
  | nil => simp [run]
  | cons p ps ih =>
    have first := h.2.2 p List.mem_cons_self
    have add := step_bits h.1 first.1
    have same : delta ts p = delta root p := by simp only [delta,summary,first.2]
    change (bits (run (replace ts p) ps) : Int) =
      (bits ts : Int) + ((p :: ps).map (delta root)).sum
    rw [ih (ready_tail h),add,same,List.map_cons,List.sum_cons]
    omega

theorem fitting_batch_has_singleton {ts : State} {ps : List Job} {cap : Nat}
    (ready : Ready ts ts ps) (nonempty : ps ≠ []) (rootFits : bits ts ≤ cap)
    (batchFits : bits (run ts ps) ≤ cap) :
    ∃ p ∈ ps, scoredBits ts p ≤ cap := by
  by_contra! impossible
  have positive (p : Job) (hp : p ∈ ps) : 0 < delta ts p := by
    have live := (ready.2.2 p hp).1
    have add := step_bits ready.1 live
    have exceeds := impossible p hp
    rw [scored_bits_exact] at exceeds
    omega
  have allFits : (bits ts : Int) + (ps.map (delta ts)).sum ≤ cap := by
    rw [← run_delta ready]
    exact_mod_cast batchFits
  obtain ⟨q,tail,rfl⟩ := List.exists_cons_of_ne_nil nonempty
  simp only [List.map_cons,List.sum_cons] at allFits
  have nonnegTail : 0 ≤ (tail.map (delta ts)).sum := by
    apply List.sum_nonneg
    intro x h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact (positive r (List.mem_cons_of_mem _ hr)).le
  have add := step_bits ready.1 (ready.2.2 q List.mem_cons_self).1
  have exceeds := impossible q List.mem_cons_self
  rw [scored_bits_exact] at exceeds
  omega

def Feasible (ts : State) (cap : Nat) : Prop :=
  ∃ ps : List Job, ps ≠ [] ∧ Ready ts ts ps ∧
    (∀ p ∈ ps, p ∈ offers ts) ∧ bits (run ts ps) ≤ cap

theorem feasible_iff_singleton {ts : State} {cap : Nat} (unique : Keyed ts) (rootFits : bits ts ≤ cap) :
    Feasible ts cap ↔ ∃ p ∈ offers ts, scoredBits ts p ≤ cap := by
  constructor
  · rintro ⟨ps,nonempty,ready,listed,small⟩
    obtain ⟨p,h,fit⟩ := fitting_batch_has_singleton ready nonempty rootFits small
    exact ⟨p,listed p h,fit⟩
  · rintro ⟨p,seen,fit⟩
    refine ⟨[p],by simp,singleton_ready unique seen,?_,?_⟩
    · intro q h
      have eq : q = p := by simpa using h
      exact eq.symm ▸ seen
    · simpa only [scored_bits_exact,run,List.foldl_cons,List.foldl_nil] using fit

def prices (ts : State) : List (Job × Nat) :=
  (offers ts).map fun p => (p,scoredBits ts p)

def cheapest (ts : State) : Option (Job × Nat) :=
  Peak.least Prod.snd (prices ts)

def affordable (cap : Nat) (ts : State) : Option Job :=
  ((cheapest ts).filter (fun x => decide (x.2 ≤ cap))).map Prod.fst

theorem affordable_spec {cap : Nat} {ts : State} {p : Job} (hit : affordable cap ts = some p) :
    p ∈ offers ts ∧ scoredBits ts p ≤ cap ∧ ∀ q ∈ offers ts, scoredBits ts p ≤ scoredBits ts q := by
  cases best : cheapest ts with
  | none => simp [affordable,best] at hit
  | some x =>
    by_cases ok : x.2 ≤ cap
    · have same : x.1 = p := by simpa [affordable,best,Option.filter,ok] using hit
      obtain ⟨live,min⟩ := Peak.least_spec best
      obtain ⟨q,listed,rfl⟩ := List.mem_map.mp live
      change q = p at same
      subst q
      exact ⟨listed,ok,fun q h => min (q,scoredBits ts q) (List.mem_map.mpr ⟨q,h,rfl⟩)⟩
    · simp [affordable,best,Option.filter,ok] at hit

theorem affordable_complete {cap : Nat} {ts : State} {p : Job}
    (listed : p ∈ offers ts) (fit : scoredBits ts p ≤ cap) : (affordable cap ts).isSome = true := by
  have live : (p,scoredBits ts p) ∈ prices ts := List.mem_map.mpr ⟨p,listed,rfl⟩
  obtain ⟨q,chosen⟩ := Option.isSome_iff_exists.mp
    (Peak.least_total (price := Prod.snd) (List.ne_nil_of_mem live))
  have enough : q.2 ≤ cap := ((Peak.least_spec chosen).2 _ live).trans fit
  have best : cheapest ts = some q := chosen
  simp [affordable,best,Option.filter,enough]

def plan (cap : Nat) (ts : State) : Option (List Job) :=
  let batch := greedy ts
  if !batch.isEmpty && decide (batchScore ts batch ≤ cap) then some batch
  else (affordable cap ts).map fun p => [p]

private theorem plan_cases {cap : Nat} {ts : State} {ps : List Job} (h : plan cap ts = some ps) :
    (ps = greedy ts ∧ ps ≠ [] ∧ batchScore ts ps ≤ cap) ∨
      ∃ p, ps = [p] ∧ affordable cap ts = some p := by
  by_cases use : (!((greedy ts).isEmpty) && decide (batchScore ts (greedy ts) ≤ cap)) = true
  · have same : greedy ts = ps := by simpa [plan,use] using h
    subst ps
    have good := Bool.and_eq_true_iff.mp use
    exact Or.inl ⟨rfl,fun empty => by simp [empty] at good,of_decide_eq_true good.2⟩
  · have picked : (affordable cap ts).map (fun p => [p]) = some ps := by
      change (if (!((greedy ts).isEmpty) && decide (batchScore ts (greedy ts) ≤ cap)) = true then
        some (greedy ts) else (affordable cap ts).map fun p => [p]) = some ps at h
      rwa [ite_eq_right use] at h
    obtain ⟨p,found,eq⟩ := Option.map_eq_some_iff.mp picked
    exact Or.inr ⟨p,eq.symm,found⟩

theorem plan_fits {cap : Nat} {ts : State} {ps : List Job} (h : plan cap ts = some ps)
    (ready : Ready ts ts ps) : ps ≠ [] ∧ bits (run ts ps) ≤ cap := by
  rcases plan_cases h with ⟨rfl,live,small⟩ | ⟨p,rfl,found⟩
  · exact ⟨live,(batch_score_exact ready) ▸ small⟩
  · refine ⟨by simp,?_⟩
    simpa only [scored_bits_exact,run,List.foldl_cons,List.foldl_nil] using (affordable_spec found).2.1

def advance (cap : Nat) (ts : State) : State :=
  ((plan cap ts).bind (Tagged.attempt ts)).getD ts

theorem advance_exact (cap : Nat) (ts : State) :
    Satisfiable (eraseKeys (advance cap ts)) ↔ Satisfiable (eraseKeys ts) := by
  unfold advance
  cases output : (plan cap ts).bind (Tagged.attempt ts) with
  | none => rfl
  | some out =>
    obtain ⟨_,_,worked⟩ := Option.bind_eq_some_iff.mp output
    exact attempt_exact worked

theorem advance_bound (cap : Nat) (ts : State) :
    bits (advance cap ts) ≤ max cap (bits ts) := by
  unfold advance
  cases output : (plan cap ts).bind (Tagged.attempt ts) with
  | none => exact Nat.le_max_right ..
  | some out =>
    obtain ⟨ps,used,worked⟩ := Option.bind_eq_some_iff.mp output
    obtain ⟨ready,rfl⟩ := attempt_eq worked
    have same := bits_perm (run_perm ready (ordered_perm ts ps).symm)
    exact (same.symm ▸ (plan_fits used ready).2).trans (Nat.le_max_left ..)

theorem advance_shortens_if_changed {cap : Nat} {ts : State} (changed : advance cap ts ≠ ts) :
    (advance cap ts).length < ts.length := by
  unfold advance at *
  cases output : (plan cap ts).bind (Tagged.attempt ts) with
  | none => exact (changed (by simp [output])).elim
  | some out =>
    obtain ⟨ps,used,worked⟩ := Option.bind_eq_some_iff.mp output
    obtain ⟨ready,rfl⟩ := attempt_eq worked
    have eq := run_length (ready_perm ready (ordered_perm ts ps).symm)
    have lt := List.length_pos_iff.mpr (plan_fits used ready).1
    have same := (ordered_perm ts ps).length_eq
    change (run ts (ordered ts ps)).length < ts.length
    omega

theorem no_false_stall {cap : Nat} {ts : State} (keyed : Keyed ts) (rootFits : bits ts ≤ cap)
    (feasible : Feasible ts cap) : advance cap ts ≠ ts := by
  obtain ⟨p,hp,fit⟩ := (feasible_iff_singleton keyed rootFits).mp feasible
  obtain ⟨q,single⟩ := Option.isSome_iff_exists.mp (affordable_complete hp fit)
  have planExists : (plan cap ts).isSome = true := by
    by_cases use : (!((greedy ts).isEmpty) && decide (batchScore ts (greedy ts) ≤ cap)) = true
    · simp [plan,use]
    · simp [plan,use,single]
  obtain ⟨ps,used⟩ := Option.isSome_iff_exists.mp planExists
  have ready : Ready ts ts ps := by
    rcases plan_cases used with ⟨rfl,_,_⟩ | ⟨r,rfl,h⟩
    · exact greedy_ready keyed
    · exact singleton_ready keyed (affordable_spec h).1
  have executed := attempt_complete ready
  have lessCount := run_length (ready_perm ready (ordered_perm ts ps).symm)
  have jobs := List.length_pos_iff.mpr (plan_fits used ready).1
  have same := (ordered_perm ts ps).length_eq
  intro unchanged
  have root : run ts (ordered ts ps) = ts := by simpa [advance,used,executed] using unchanged
  rw [root] at lessCount
  omega

def runWithin (cap : Nat) (ts : State) : State := (advance cap)^[ts.length] ts

theorem iterates_bound (cap : Nat) (ts : State) (n : Nat) :
    bits ((advance cap)^[n] ts) ≤ max cap (bits ts) := by
  induction n with
  | zero => exact Nat.le_max_right ..
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (advance_bound _ _).trans (max_le (Nat.le_max_left ..) ih)

theorem advance_keyed {cap : Nat} {ts : State} (keyed : Keyed ts) : Keyed (advance cap ts) := by
  have runKeyed (ps : List Job) (t : State) (unique : Keyed t) : Keyed (run t ps) := by
    induction ps generalizing t with
    | nil => exact unique
    | cons p ps ih => exact ih _ (keyed_replace unique p)
  unfold advance
  cases output : (plan cap ts).bind (Tagged.attempt ts) with
  | none => exact keyed
  | some out =>
    obtain ⟨ps,_,worked⟩ := Option.bind_eq_some_iff.mp output
    obtain ⟨_,rfl⟩ := attempt_eq worked
    exact runKeyed _ _ keyed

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

theorem run_within_no_feasible {cap : Nat} {ts : State} (keyed : Keyed ts) (fits : bits ts ≤ cap) :
    ¬ Feasible (runWithin cap ts) cap := by
  have keys (n : Nat) : Keyed ((advance cap)^[n] ts) := by
    induction n with
    | zero => exact keyed
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact advance_keyed ih
  have endFits : bits (runWithin cap ts) ≤ cap :=
    (iterates_bound cap ts _).trans (max_le (Nat.le_refl _) fits)
  intro feasible
  exact no_false_stall (keys _) endFits feasible (run_within_fixed cap ts)

theorem run_within_exact (cap : Nat) (ts : State) :
    Satisfiable (eraseKeys (runWithin cap ts)) ↔ Satisfiable (eraseKeys ts) := by
  have exactAt (n : Nat) : Satisfiable (eraseKeys ((advance cap)^[n] ts)) ↔ Satisfiable (eraseKeys ts) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',advance_exact,ih]
  exact exactAt _

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.Forecast
