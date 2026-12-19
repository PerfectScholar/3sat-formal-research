import ResidualProbeSharedSeedPairCoverComponentBandRepeat

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Repeated

open TwinQuotient (WeightedQuery weightedWithin)
open Function

/-- An outer none is live. An outer some freezes the state, with an answer if one was forced. -/
abbrev Status := Option (Option Bool)
abbrev State := Status × List Row

def judge (q : WeightedQuery) (rows : List Row) : Option Bool :=
  let sum := totals rows
  if sum.2 ≤ q.2 then some true else if q.2 < sum.1 then some false else none

def vote (q : WeightedQuery) (results : List Response) : Option Bool :=
  (results.findSome? Prod.fst).orElse fun _ => judge q (updated results)

def mark (q : WeightedQuery) (old : List Row) (results : List Response) : Status :=
  match vote q results with
  | some b => some (some b)
  | none => if updated results = old then some none else none

def scan (cap width : Nat) (q : WeightedQuery) (rows : List Row) : State :=
  let results := offers cap width q rows
  (mark q rows results,updated results)

def advance (cap width : Nat) (q : WeightedQuery) (s : State) : State :=
  match s.1 with
  | some _ => s
  | none => scan cap width q s.2

def start (cap : Nat) (q : WeightedQuery) : State := (none,catalog cap q.1)

def steps (cap width : Nat) (q : WeightedQuery) (n : Nat) : State :=
  (advance cap width q)^[n] (start cap q)

def Stalled (cap width : Nat) (q : WeightedQuery) (rows : List Row) : Prop :=
  (totals rows).1 ≤ q.2 ∧ q.2 < (totals rows).2 ∧
    ∀ r ∈ rows, r.2.1 < r.2.2 → ComponentBands.portfolio cap width ((r.1,q.1.2),
      probeAt q.2 r.2 (otherBounds (totals rows) r)) = none

structure Sound (cap width : Nat) (q : WeightedQuery) (s : State) : Prop where
  apart : s.2.Pairwise Apart
  valid : ∀ r ∈ s.2, Certified (r.1,q.1.2) r.2
  edges : ∀ e, e ∈ graphs s.2 ↔ e ∈ q.1.1
  answer : ∀ b, s.1 = some (some b) → (b = true ↔ weightedWithin q)
  stalled : s.1 = some none → Stalled cap width q s.2

private theorem cover_congr {q : WeightedQuery} {rows : List Row}
    (edges : ∀ e, e ∈ graphs rows ↔ e ∈ q.1.1) :
    weightedWithin ((graphs rows,q.1.2),q.2) ↔ weightedWithin q := by
  change weightedWithin ((graphs rows,q.1.2),q.2) ↔ weightedWithin ((q.1.1,q.1.2),q.2)
  simp only [weightedWithin,edgeCover,edges]

theorem judge_exact {q : WeightedQuery} {rows : List Row} {b : Bool}
    (cert : Certified (graphs rows,q.1.2) (totals rows)) (found : judge q rows = some b) :
    b = true ↔ weightedWithin ((graphs rows,q.1.2),q.2) := by
  unfold judge at found
  dsimp only at found
  split at found
  · rename_i affordable
    have hb := Option.some.inj found
    subst b
    obtain ⟨s,cover,pay⟩ := cert.upper
    exact ⟨fun _ => ⟨s,cover,pay.trans affordable⟩,fun _ => rfl⟩
  · split at found
    · rename_i unaffordable
      have hb := Option.some.inj found
      subst b
      exact ⟨fun h => (Bool.false_ne_true h).elim,fun feasible =>
        (Nat.not_le_of_gt unaffordable (cert.lower _ feasible)).elim⟩
    · contradiction

private theorem judge_open {q : WeightedQuery} {rows : List Row} (h : judge q rows = none) :
    (totals rows).1 ≤ q.2 ∧ q.2 < (totals rows).2 := by
  unfold judge at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i noYes
    split at h
    · contradiction
    · rename_i noNo
      exact ⟨Nat.le_of_not_gt noNo,Nat.lt_of_not_ge noYes⟩

theorem stalled_of_unchanged {cap width : Nat} {q : WeightedQuery} {rows : List Row}
    (apart : rows.Pairwise Apart) (valid : ∀ r ∈ rows, Certified (r.1,q.1.2) r.2)
    (still : updated (offers cap width q rows) = rows) (undecided : vote q (offers cap width q rows) = none) :
    Stalled cap width q rows := by
  cases first : (offers cap width q rows).findSome? Prod.fst with
  | some b => simp [vote,first] at undecided
  | none =>
    have openTotal : judge q rows = none := by simpa [vote,first,still] using undecided
    obtain ⟨low,high⟩ := judge_open openTotal
    refine ⟨low,high,fun r here opened => ?_⟩
    have dispatch : offers cap width q rows = rows.map (inspect cap width q.1.2 q.2 (totals rows)) := by
      simp [offers,low,high]
    rw [dispatch] at first
    have zero : (inspect cap width q.1.2 q.2 (totals rows) r).1 = none :=
      List.findSome?_eq_none_iff.mp first _ (List.mem_map_of_mem here)
    have unchanged : (inspect cap width q.1.2 q.2 (totals rows) r).2 = r := by
      rw [dispatch] at still
      have sameMap : rows.map (fun r => (inspect cap width q.1.2 q.2 (totals rows) r).2) =
          rows.map id := by simpa [updated,List.map_map,Function.comp_def] using still
      exact List.map_eq_map_iff.mp sameMap r here
    cases found : ComponentBands.portfolio cap width ((r.1,q.1.2),
        probeAt q.2 r.2 (otherBounds (totals rows) r)) with
    | none => rfl
    | some b =>
      have progress := inspect_resolves_or_halves here apart valid opened low high found
      rw [zero,unchanged] at progress
      have half := progress.resolve_left (by simp)
      unfold gap at half
      omega

theorem stalled_scan {cap width : Nat} {q : WeightedQuery} {rows : List Row}
    (stalled : Stalled cap width q rows) : scan cap width q rows = (some none,rows) := by
  obtain ⟨low,high,noReply⟩ := stalled
  have empty : offers cap width q rows = rows.map (fun r => (none,r)) := by
    unfold offers
    dsimp only
    rw [ite_eq_left (And.intro low high)]
    apply List.map_eq_map_iff.mpr
    intro r here
    by_cases opened : r.2.1 < r.2.2
    · simp only [inspect,ite_eq_left opened,noReply r here opened,respond]
    · simp only [inspect,ite_eq_right opened]
  have unchanged : updated (offers cap width q rows) = rows := by
    rw [empty]
    simp [updated,List.map_map,Function.comp_def]
  have noVote : (offers cap width q rows).findSome? Prod.fst = none := by
    rw [empty]
    apply List.findSome?_eq_none_iff.mpr
    intro r member
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    rfl
  have inside : judge q rows = none := by
    simp [judge,Nat.not_le_of_gt high,Nat.not_lt_of_ge low]
  simp [scan,mark,vote,unchanged,noVote,inside]

private theorem next_apart {cap width : Nat} {q : WeightedQuery} {rows : List Row}
    (apart : rows.Pairwise Apart) : (updated (offers cap width q rows)).Pairwise Apart := by
  have h : List.Pairwise (fun a b : Edges => Disjoint (vertices a).toFinset (vertices b).toFinset)
      ((updated (offers cap width q rows)).map Prod.fst) := by
    rw [offers_graphs]
    exact List.pairwise_map.mpr apart
  exact (List.pairwise_map (f := (Prod.fst : Row → Edges))).mp h

theorem scan_sound {cap width : Nat} {q : WeightedQuery} {s : State}
    (old : Sound cap width q s) : Sound cap width q (scan cap width q s.2) := by
  let results := offers cap width q s.2
  have apart := next_apart (cap := cap) (width := width) (q := q) old.apart
  have valid := offers_certified (cap := cap) (width := width) (q := q) old.valid
  have edges : ∀ e, e ∈ graphs (updated results) ↔ e ∈ q.1.1 := by
    have same := congrArg List.flatten (offers_graphs cap width q s.2)
    intro e
    change e ∈ ((updated results).map Prod.fst).flatten ↔ e ∈ q.1.1
    rw [same]
    exact old.edges e
  refine ⟨apart,valid,edges,?_,?_⟩
  · intro b accepted
    change mark q s.2 results = some (some b) at accepted
    cases v : vote q results with
    | none =>
      by_cases still : updated results = s.2 <;> simp [mark,v,still] at accepted
    | some answer =>
      have eq : answer = b := by simpa [mark,v] using accepted
      subst answer
      cases found : results.findSome? Prod.fst with
      | some decision =>
        have hb : decision = b := by simpa [vote,found] using v
        subst decision
        exact (offers_decides old.apart old.valid found).trans (cover_congr old.edges)
      | none =>
        have agreed : judge q (updated results) = some b := by simpa [vote,found] using v
        exact (judge_exact (total_certified apart valid) agreed).trans (cover_congr edges)
  · intro stalled
    change mark q s.2 results = some none at stalled
    cases found : vote q results with
    | some yes => simp [mark,found] at stalled
    | none =>
      have still : updated results = s.2 := by
        by_contra moved
        simp [mark,found,moved] at stalled
      change Stalled cap width q (updated results)
      rw [still]
      exact stalled_of_unchanged old.apart old.valid still found

theorem advance_frozen {cap width : Nat} {q : WeightedQuery} {s : State} {answer : Option Bool}
    (closed : s.1 = some answer) : advance cap width q s = s := by simp [advance,closed]

theorem advance_sound {cap width : Nat} {q : WeightedQuery} {s : State}
    (old : Sound cap width q s) : Sound cap width q (advance cap width q s) := by
  cases h : s.1 with
  | some outcome => rwa [advance_frozen h]
  | none => simpa only [advance,h] using scan_sound old

theorem start_sound (cap width : Nat) (q : WeightedQuery) : Sound cap width q (start cap q) :=
  ⟨catalog_apart cap q.1,fun _ => catalog_valid,catalog_edges cap q.1,
    fun _ bad => by contradiction,fun bad => by contradiction⟩

theorem advance_refines {cap width : Nat} {q : WeightedQuery} {s : State}
    (old : Sound cap width q s) : List.Forall₂ Refines s.2 (advance cap width q s).2 := by
  cases h : s.1 with
  | some outcome =>
    rw [advance_frozen h]
    exact List.forall₂_same.mpr (fun r _ => refines_self r)
  | none => simpa only [advance,h,scan] using (offers_improve (cap := cap) (width := width)
      (q := q) old.apart old.valid).1

theorem advance_loses_potential {cap width : Nat} {q : WeightedQuery} {s : State}
    (old : Sound cap width q s) (live : (advance cap width q s).1 = none) :
    s.1 = none ∧ potential (advance cap width q s).2 < potential s.2 := by
  cases status : s.1 with
  | some outcome =>
    rw [advance_frozen status,status] at live
    contradiction
  | none =>
    refine ⟨rfl,?_⟩
    have smaller := (offers_improve (cap := cap) (width := width) (q := q) old.apart old.valid).2
    simp only [advance,status,scan] at live ⊢
    exact smaller.resolve_left (fun eq => by
      unfold mark at live
      cases found : vote q (offers cap width q s.2) <;> simp [found,eq] at live)

theorem steps_succ (cap width : Nat) (q : WeightedQuery) (n : Nat) :
    steps cap width q (n+1) = advance cap width q (steps cap width q n) := by
  simp only [steps,Function.iterate_succ_apply']

theorem steps_sound (cap width : Nat) (q : WeightedQuery) (n : Nat) :
    Sound cap width q (steps cap width q n) := by
  induction n with
  | zero => exact start_sound cap width q
  | succ n ih => rw [steps_succ]; exact advance_sound ih

theorem steps_stay {cap width n : Nat} {q : WeightedQuery} {outcome : Option Bool}
    (closed : (steps cap width q n).1 = some outcome) (extra : Nat) :
    steps cap width q (n+extra) = steps cap width q n := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    rw [Nat.add_succ,steps_succ,ih,advance_frozen closed]

theorem steps_refine (cap width : Nat) (q : WeightedQuery) (n : Nat) :
    List.Forall₂ Refines (start cap q).2 (steps cap width q n).2 := by
  induction n with
  | zero => exact List.forall₂_same.mpr (fun r _ => refines_self r)
  | succ n ih => rw [steps_succ]; exact rows_refine_trans ih (advance_refines (steps_sound cap width q n))

theorem live_uses_potential (cap width : Nat) (q : WeightedQuery) (n : Nat)
    (active : (steps cap width q n).1 = none) :
    potential (steps cap width q n).2 + n ≤ potential (start cap q).2 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [steps_succ] at active ⊢
    obtain ⟨before,after⟩ := advance_loses_potential (steps_sound cap width q n) active
    have used := ih before
    omega

theorem enough_steps_stop (cap width : Nat) (q : WeightedQuery) (n : Nat)
    (enough : potential (start cap q).2 < n) : (steps cap width q n).1.isSome = true := by
  cases found : (steps cap width q n).1 with
  | some outcome => rfl
  | none =>
    have used := live_uses_potential cap width q n found
    omega

def finish (cap : Nat) (q : WeightedQuery) (s : State) : Option Bool :=
  match s.1 with
  | some (some v) => some v
  | _ => (applyRows q s.2).bind (continueWith cap)

theorem finish_exact {cap width : Nat} {q : WeightedQuery} {s : State} {b : Bool}
    (invariant : Sound cap width q s) (found : finish cap q s = some b) :
    b = true ↔ weightedWithin q := by
  have residual : ∀ {r}, (applyRows q s.2).bind (continueWith cap) = some r → (r = true ↔ weightedWithin q) := by
    intro r output
    cases reduced : applyRows q s.2 with
    | none => simp [reduced] at output
    | some q' =>
      have answer : continueWith cap q' = some r := by simpa [reduced] using output
      exact (continue_exact answer).trans
        (apply_rows_exact invariant.apart invariant.valid invariant.edges reduced)
  cases hs : s.1 with
  | none => exact residual (by simpa [finish,hs] using found)
  | some result =>
    cases result with
    | none => exact residual (by simpa [finish,hs] using found)
    | some v =>
      have hb : v = b := by simpa [finish,hs] using found
      subst b
      exact invariant.answer v hs

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Repeated
