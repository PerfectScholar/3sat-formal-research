import ResidualAffinePhaseMaskSignedParallel

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Parallel

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Bits Covered worlds extend mem_worlds)

abbrev State := Option (Table × Bool)

def checked (cap : Nat) (ts : Table) (active : Bool) : State :=
  (clip cap ts).map fun out => (out,active)

def tick (cap : Nat) (state : State) : State :=
  state.bind fun (ts,active) =>
    if active then
      match fuseOnce ts with
      | none => checked cap ts false
      | some out => checked cap (normalize out) true
    else some (ts,false)

def passes (ts : Table) : List Bool := (List.range (ts.length+1)).map (fun _ => true)

def polish (cap : Nat) (ts : Table) : Option Table :=
  ((passes ts).foldl (fun st _ => tick cap st) (some (ts,true))).map Prod.fst

theorem checked_result {cap : Nat} {ts out : Table} {active flag : Bool}
    (hit : checked cap ts active = some (out,flag)) :
    out = ts ∧ flag = active ∧ (encTable ts).length ≤ cap := by
  by_cases fits : (encTable ts).length ≤ cap <;> simp_all [checked,clip]

private theorem tick_value {cap : Nat} {s : State} {out : Table} {flag : Bool}
    (hit : tick cap s = some (out,flag)) (a : Assignment) :
    (s.map fun p => value a p.1) = some (value a out) := by
  cases s with
  | none => simp [tick] at hit
  | some p =>
    rcases p with ⟨ts,b⟩
    cases b with
    | false =>
      have eq : ts = out := congrArg Prod.fst (Option.some.inj hit)
      simp [eq]
    | true =>
      cases h : fuseOnce ts with
      | none =>
        have law := checked_result (show checked cap ts false = some (out,flag) by simpa [tick,h] using hit)
        simp [law.1]
      | some v =>
        have law := checked_result (show checked cap (normalize v) true = some (out,flag) by simpa [tick,h] using hit)
        simp [law.1,normalize_value,fuseOnce_value h]

private theorem tick_rank {cap : Nat} {s : State} {out : Table}
    (hit : tick cap s = some (out,true)) :
    ∃ ts, s = some (ts,true) ∧ out.length + 1 ≤ ts.length := by
  rcases s with _ | ⟨ts,b⟩
  · simp [tick] at hit
  cases b
  · simp [tick] at hit
  cases h : fuseOnce ts with
  | none =>
    have law := checked_result (show checked cap ts false = some (out,true) by simpa [tick,h] using hit)
    simp at law
  | some v =>
    have law := checked_result (show checked cap (normalize v) true = some (out,true) by simpa [tick,h] using hit)
    refine ⟨ts,rfl,?_⟩
    rw [law.1,← fuseOnce_shrinks h]
    exact Nat.add_le_add_right (normalize_length v) 1

private theorem tick_stable {cap : Nat} {s : State} {out : Table}
    (hit : tick cap s = some (out,false)) :
    s = some (out,false) ∨ fuseOnce out = none := by
  rcases s with _ | ⟨ts,b⟩
  · simp [tick] at hit
  cases b
  · exact Or.inl hit
  cases h : fuseOnce ts with
  | none =>
    have law := checked_result (show checked cap ts false = some (out,false) by simpa [tick,h] using hit)
    exact Or.inr (law.1.symm ▸ h)
  | some v =>
    have law := checked_result (show checked cap (normalize v) true = some (out,false) by simpa [tick,h] using hit)
    simp at law

private theorem fold_rank {cap : Nat} {s : State} {out : Table} {bs : List Bool}
    (hit : bs.foldl (fun s _ => tick cap s) s = some (out,true)) :
    ∃ ts, s = some (ts,true) ∧ out.length + bs.length ≤ ts.length := by
  induction bs generalizing s with
  | nil => exact ⟨out,hit,by simp⟩
  | cons _ bs ih =>
    obtain ⟨middle,e,r⟩ := ih hit
    obtain ⟨ts,start,r'⟩ := tick_rank e
    refine ⟨ts,start,?_⟩
    simp only [List.length_cons]
    omega

private theorem fold_stable {cap : Nat} {s : State} {out : Table} {bs : List Bool}
    (hit : bs.foldl (fun s _ => tick cap s) s = some (out,false)) :
    s = some (out,false) ∨ fuseOnce out = none := by
  induction bs generalizing s with
  | nil => exact Or.inl hit
  | cons _ bs ih =>
    rcases ih hit with prior | fixed
    · exact tick_stable prior
    · exact Or.inr fixed

private theorem fold_value {cap : Nat} {s : State} {out : Table} {flag : Bool} {bs : List Bool}
    (hit : bs.foldl (fun s _ => tick cap s) s = some (out,flag)) (a : Assignment) :
    (s.map fun p => value a p.1) = some (value a out) := by
  induction bs generalizing s with
  | nil =>
    change s = some (out,flag) at hit
    rw [hit]
    rfl
  | cons _ bs ih =>
    change bs.foldl (fun st _ => tick cap st) (tick cap s) = some (out,flag) at hit
    have rest := ih hit
    cases h : tick cap s with
    | none => simp [h] at rest
    | some p =>
      obtain ⟨ys,b⟩ := p
      exact (tick_value h a).trans (by simpa only [h,Option.map_some] using rest)

theorem polish_value {cap : Nat} {ts out : Table} (hit : polish cap ts = some out) (a : Assignment) :
    value a out = value a ts := by
  obtain ⟨⟨tab,b⟩,stepHit,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact (Option.some.inj (fold_value stepHit a)).symm

theorem polish_stable {cap : Nat} {ts out : Table} (hit : polish cap ts = some out) :
    fuseOnce out = none := by
  obtain ⟨⟨tab,b⟩,stepHit,rfl⟩ := Option.map_eq_some_iff.mp hit
  cases b with
  | false =>
    rcases fold_stable stepHit with impossible | stable
    · simp at impossible
    · exact stable
  | true =>
    obtain ⟨input,e,tooMany⟩ := fold_rank stepHit
    have eq : ts = input := congrArg Prod.fst (Option.some.inj e)
    simp only [passes,List.length_map,List.length_range,← eq] at tooMany
    omega

private theorem tick_fits {cap : Nat} {s : State} {out : Table} {flag : Bool}
    (old : ∀ t, s = some (t,false) → (encTable t).length ≤ cap)
    (hit : tick cap s = some (out,flag)) : (encTable out).length ≤ cap := by
  rcases s with _ | ⟨ts,b⟩
  · simp [tick] at hit
  cases b with
  | false =>
    have eq : ts = out := congrArg Prod.fst (Option.some.inj hit)
    rw [← eq]
    exact old ts rfl
  | true =>
    cases h : fuseOnce ts with
    | none =>
      have law := checked_result (show checked cap ts false = some (out,flag) by simpa [tick,h] using hit)
      simpa only [law.1] using law.2.2
    | some v =>
      have law := checked_result (show checked cap (normalize v) true = some (out,flag) by simpa [tick,h] using hit)
      simpa only [law.1] using law.2.2

theorem polish_fits {cap : Nat} {ts out : Table} (hit : polish cap ts = some out) :
    (encTable out).length ≤ cap := by
  obtain ⟨⟨tab,b⟩,stepHit,rfl⟩ := Option.map_eq_some_iff.mp hit
  have nonempty : passes ts ≠ [] := by simp [passes]
  cases h : passes ts with
  | nil => exact (nonempty h).elim
  | cons _ bs =>
    rw [h,List.foldl_cons] at stepHit
    have boundedFold {s : State} {xs : List Bool}
        (fits : ∀ t flag, s = some (t,flag) → (encTable t).length ≤ cap)
        (result : xs.foldl (fun st _ => tick cap st) s = some (tab,b)) : (encTable tab).length ≤ cap := by
      induction xs generalizing s with
      | nil => exact fits tab b result
      | cons _ tail ih =>
        exact ih (fun t flag ht => tick_fits (fun v hv => fits v false hv) ht) result
    exact boundedFold (fun t flag ht => tick_fits (by simp) ht) stepHit

def advance (cap : Nat) (state : Option Table) (c : Row) : Option Table :=
  state.bind fun ts => polish cap (step ts c)

def bounded (cap : Nat) (q : Query) : Option Table :=
  q.2.foldl (advance cap) (clip cap (start q.1))

private theorem advance_value {cap : Nat} {state : Option Table} {c : Row} {out : Table}
    (hit : advance cap state c = some out) (a : Assignment) :
    ∃ ts, state = some ts ∧ value a out = if c.eval a = true then value a ts else 0 := by
  cases state with
  | none => simp [advance] at hit
  | some ts => exact ⟨ts,rfl,(polish_value hit a).trans (step_value a ts c)⟩

private theorem bounded_value_aux {cap : Nat} {state : Option Table} {f : CNF Nat} {out : Table}
    (hit : f.foldl (advance cap) state = some out) (a : Assignment) :
    ∃ ts, state = some ts ∧ value a out = if f.eval a = true then value a ts else 0 := by
  induction f generalizing state with
  | nil => exact ⟨out,hit,by simp⟩
  | cons c cs ih =>
    obtain ⟨t,eq,form⟩ := ih hit
    obtain ⟨ts,start,ind⟩ := advance_value eq a
    refine ⟨ts,start,?_⟩
    rw [form,ind,CNF.eval_cons]
    cases c.eval a <;> cases CNF.eval a cs <;> rfl

theorem bounded_value {cap : Nat} {q : Query} {out : Table} (hit : bounded cap q = some out) (a : Assignment) :
    value a out = value a (run q.1 q.2) := by
  obtain ⟨ts,startHit,form⟩ := bounded_value_aux hit a
  have eq : ts = start q.1 := by
    by_cases h : (encTable (start q.1)).length ≤ cap <;> simp_all [clip]
  rw [form,eq,run,SignedCoverStream.fold_value]

open scoped BigOperators

theorem equal_total_zero {ts us : Table} (pointwise : ∀ a, value a ts = value a us) :
    total ts = 0 ↔ total us = 0 := by
  classical
  let s := (XORSAT.labels ((ts ++ us).flatMap Prod.fst)).toFinset
  have scope (t : Entry) (used : t ∈ ts ++ us) : Covered s t.1 := by
    intro e he v hv
    exact List.mem_toFinset.mpr (XORSAT.mem_labels.mpr ⟨e,List.mem_flatMap.mpr ⟨t,used,he⟩,hv⟩)
  have positive : ((worlds s []).card : Int) ≠ 0 := by
    have h : 0 < (worlds s []).card := Finset.card_pos.mpr ⟨fun _ => false,by simp [mem_worlds,AffineSystem.Holds]⟩
    exact_mod_cast h.ne'
  have cancel (ps : Table) (within : ps ⊆ ts ++ us) :
      total ps = 0 ↔ ∑ a : Bits s, value (extend s a) ps = 0 := by
    have law := total_exact (fun t used => scope t (within used))
    have power : (2 : Int)^sizeBudget ps ≠ 0 := pow_ne_zero _ (by decide)
    constructor
    · intro h
      rw [h,zero_mul] at law
      exact (mul_eq_zero.mp law.symm).resolve_left power
    · intro h
      rw [h,mul_zero] at law
      exact (mul_eq_zero.mp law).resolve_right positive
  rw [cancel ts (fun _ h => List.mem_append_left _ h),cancel us (fun _ h => List.mem_append_right _ h)]
  simp_rw [pointwise]

def decideBounded (cap : Nat) (q : Query) : Option Bool :=
  (bounded cap q).map fun ts => decide (total ts ≠ 0)

theorem decideBounded_exact {cap : Nat} {q : Query} {b : Bool} (h : decideBounded cap q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := by
  obtain ⟨out,hit,eq⟩ := Option.map_eq_some_iff.mp h
  change decide (total out ≠ 0) = b at eq
  rw [← eq,decide_eq_true_eq]
  exact (not_congr ((equal_total_zero (bounded_value hit)).trans (run_total_zero q))).trans not_not

theorem target_coverage {cap : Nat} {F : AffineRows.Equations} {c : Row} {f : CNF Nat} {b : Bool}
    (h : decideBounded cap (AffineClauseVolume.deny c ++ F,f) = some b) :
    b = false ↔ SharedCoverMass.CoversTarget F c f := by
  have tested := decideBounded_exact h
  have empty : (¬ AffineClauseVolume.Satisfiable (AffineClauseVolume.deny c ++ F,f)) ↔
      SharedCoverMass.CoversTarget F c f := by
    constructor
    · intro none a on miss
      apply Bool.eq_false_iff.mpr
      intro yes
      exact none ⟨a,(AffineRelativeBasis.holds_append ..).mpr ⟨(AffineClauseVolume.deny_exact ..).mpr miss,on⟩,yes⟩
    · rintro all ⟨a,board,yes⟩
      obtain ⟨miss,on⟩ := (AffineRelativeBasis.holds_append ..).mp board
      exact Bool.false_ne_true ((all a on ((AffineClauseVolume.deny_exact ..).mp miss)).symm.trans yes)
  exact (Bool.eq_false_iff.trans (not_congr tested)).trans empty

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Parallel
