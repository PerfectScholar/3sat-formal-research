import ResidualProbeSharedSeedPairCoverComponentBandCombined

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Combined

open TwinQuotient (WeightedQuery weightedWithin)
open Repeated (State Sound Refines refines_self rows_refine_trans)
open Function

def resume (oracle : Flanks.Oracle) (q : WeightedQuery) (s : State) : State :=
  if s.1 = some none then
    let replies := Flanks.offers oracle q s.2
    (Repeated.mark q s.2 replies,updated replies)
  else s

def advanceWith (central : WeightedQuery → State → State) (oracle : Flanks.Oracle)
    (q : WeightedQuery) (s : State) : State :=
  match s.1 with
  | some _ => s
  | none => resume oracle q (central q s)

def advance (cap width : Nat) (q : WeightedQuery) (s : State) : State :=
  advanceWith (Repeated.advance cap width) (ComponentBands.portfolio cap width) q s

def steps (cap width : Nat) (q : WeightedQuery) (n : Nat) : State :=
  (advance cap width q)^[n] (Repeated.start cap q)

private theorem mark_stalled {q : WeightedQuery} {rows : List Row} {replies : List Response}
    (stop : Repeated.mark q rows replies = some none) :
    Repeated.vote q replies = none ∧ updated replies = rows := by
  cases h : Repeated.vote q replies with
  | some v => simp [Repeated.mark,h] at stop
  | none =>
    refine ⟨rfl,?_⟩
    by_contra changed
    simp [Repeated.mark,h,changed] at stop

private theorem mark_live {q : WeightedQuery} {rows : List Row} {replies : List Response}
    (status : Repeated.mark q rows replies = none) : updated replies ≠ rows := by
  intro equal
  cases h : Repeated.vote q replies <;> simp [Repeated.mark,h,equal] at status

private theorem cover_same {q : WeightedQuery} {rows : List Row}
    (edges : ∀ e, e ∈ graphs rows ↔ e ∈ q.1.1) :
    weightedWithin ((graphs rows,q.1.2),q.2) ↔ weightedWithin q := by
  change weightedWithin ((graphs rows,q.1.2),q.2) ↔ weightedWithin ((q.1.1,q.1.2),q.2)
  simp only [weightedWithin,edgeCover,edges]

theorem resume_sound {oracle : Flanks.Oracle} {cap width : Nat} {q : WeightedQuery} {s : State}
    (sound : Flanks.Sound oracle) (old : Sound cap width q s) :
    Sound cap width q (resume oracle q s) := by
  by_cases paused : s.1 = some none
  · rw [resume,ite_eq_left paused]
    let replies := Flanks.offers oracle q s.2
    have graphsReady := Flanks.offers_graphs oracle q s.2
    have apart : (updated replies).Pairwise Apart := by
      have same : List.Pairwise (fun a b : Edges => Disjoint (vertices a).toFinset (vertices b).toFinset)
          ((updated replies).map Prod.fst) := by
        rw [graphsReady]
        exact List.pairwise_map.mpr old.apart
      exact (List.pairwise_map (f := (Prod.fst : Row → Edges))).mp same
    have valid : ∀ r ∈ updated replies, Certified (r.1,q.1.2) r.2 := by
      intro r member
      obtain ⟨reply,found,rfl⟩ := List.mem_map.mp member
      obtain ⟨row,present,rfl⟩ := List.mem_map.mp found
      exact Flanks.inspect_certified sound (old.valid row present)
    have edges : ∀ e, e ∈ graphs (updated replies) ↔ e ∈ q.1.1 := by
      intro e
      change e ∈ ((updated replies).map Prod.fst).flatten ↔ e ∈ q.1.1
      rw [graphsReady]
      exact old.edges e
    refine ⟨apart,valid,edges,?_,?_⟩
    · intro a accepted
      change Repeated.mark q s.2 replies = some (some a) at accepted
      cases voted : Repeated.vote q replies with
      | none => by_cases same : updated replies = s.2 <;> simp [Repeated.mark,voted,same] at accepted
      | some b =>
        have eq : b = a := by simpa [Repeated.mark,voted] using accepted
        subst b
        cases direct : replies.findSome? Prod.fst with
        | none =>
          have checked : Repeated.judge q (updated replies) = some a := by simpa [Repeated.vote,direct] using voted
          exact (Repeated.judge_exact (total_certified apart valid) checked).trans (cover_same edges)
        | some ans =>
          have eq : ans = a := by simpa [Repeated.vote,direct] using voted
          subst ans
          obtain ⟨reply,present,checked⟩ := List.exists_of_findSome?_eq_some direct
          obtain ⟨row,member,rfl⟩ := List.mem_map.mp present
          exact (Flanks.inspect_decides sound member old.apart old.valid checked).trans (cover_same old.edges)
    · intro frozen
      change Repeated.mark q s.2 replies = some none at frozen
      change Repeated.Stalled cap width q (updated replies)
      rw [(mark_stalled frozen).2]
      exact old.stalled paused
  · rwa [resume,ite_eq_right paused]

def NoFlankReply (oracle : Flanks.Oracle) (q : WeightedQuery) (rows : List Row) : Prop :=
  ∀ r ∈ rows, r.2.1 < r.2.2 →
    Flanks.pick oracle (r.1,q.1.2) (probeAt q.2 r.2 (otherBounds (totals rows) r)) r.2 = none

theorem resume_stalled {oracle : Flanks.Oracle} {q : WeightedQuery} {s : State}
    (closed : (resume oracle q s).1 = some none) :
    NoFlankReply oracle q (resume oracle q s).2 := by
  by_cases paused : s.1 = some none
  · rw [resume,ite_eq_left paused] at closed ⊢
    dsimp only at closed ⊢
    obtain ⟨silent,same⟩ := mark_stalled closed
    rw [same]
    intro r member opened
    have zero : (Flanks.offers oracle q s.2).findSome? Prod.fst = none := by
      cases h : (Flanks.offers oracle q s.2).findSome? Prod.fst
      · rfl
      · simp [Repeated.vote,h] at silent
    have noDecision : (Flanks.inspect oracle q.1.2 q.2 (totals s.2) r).1 = none :=
      List.findSome?_eq_none_iff.mp zero _ (List.mem_map_of_mem member)
    have sameMap : s.2.map (fun row => (Flanks.inspect oracle q.1.2 q.2 (totals s.2) row).2) =
        s.2.map id := by simpa [Flanks.offers,updated,List.map_map,Function.comp_def] using same
    have rowSame := List.map_eq_map_iff.mp sameMap r member
    change (Flanks.inspect oracle q.1.2 q.2 (totals s.2) r).2 = r at rowSame
    cases found : Flanks.pick oracle (r.1,q.1.2) (probeAt q.2 r.2 (otherBounds (totals s.2) r)) r.2 with
    | none => rfl
    | some answer =>
      have contraction := Flanks.inspect_decides_or_contracts opened (by rw [found]; rfl)
      rw [noDecision,rowSame] at contraction
      have impossible := contraction.resolve_left (by decide)
      unfold gap at impossible
      omega
  · rw [resume,ite_eq_right paused] at closed
    exact (paused closed).elim

theorem advance_frozen {cap width : Nat} {q : WeightedQuery} {s : State} {o : Option Bool}
    (frozen : s.1 = some o) : advance cap width q s = s := by simp [advance,advanceWith,frozen]

private theorem advance_live {cap width : Nat} {q : WeightedQuery} {s : State}
    (h : s.1 = none) :
    advance cap width q s =
      resume (ComponentBands.portfolio cap width) q (Repeated.scan cap width q s.2) := by
  simp [advance,advanceWith,Repeated.advance,h]

theorem advance_sound {cap width : Nat} {q : WeightedQuery} {s : State}
    (old : Sound cap width q s) : Sound cap width q (advance cap width q s) := by
  cases h : s.1 with
  | some _ => rwa [advance_frozen h]
  | none =>
    rw [advance_live h]
    exact resume_sound (fun _ _ => ComponentBands.portfolio_exact) (Repeated.scan_sound old)

theorem advance_refines {cap width : Nat} {q : WeightedQuery} {s : State}
    (old : Sound cap width q s) : List.Forall₂ Refines s.2 (advance cap width q s).2 := by
  cases h : s.1 with
  | some _ =>
    rw [advance_frozen h]
    exact List.forall₂_same.mpr (fun r _ => refines_self r)
  | none =>
    rw [advance_live h]
    let middle := Repeated.scan cap width q s.2
    have central : List.Forall₂ Refines s.2 middle.2 := (central_improves old.apart old.valid).1
    by_cases paused : middle.1 = some none
    · change List.Forall₂ Refines s.2 (resume _ q middle).2
      rw [resume,ite_eq_left paused]
      exact rows_refine_trans central (flank_improves (ComponentBands.portfolio cap width) q middle.2).1
    · change List.Forall₂ Refines s.2 (resume _ q middle).2
      rwa [resume,ite_eq_right paused]

theorem advance_decreases {cap width : Nat} {q : WeightedQuery} {s : State}
    (old : Sound cap width q s) (live : (advance cap width q s).1 = none) :
    s.1 = none ∧ potential (advance cap width q s).2 < potential s.2 := by
  cases before : s.1 with
  | some _ =>
    rw [advance_frozen before,before] at live
    contradiction
  | none =>
    refine ⟨rfl,?_⟩
    rw [advance_live before] at live ⊢
    let middle := Repeated.scan cap width q s.2
    let oracle := ComponentBands.portfolio cap width
    change (resume oracle q middle).1 = none at live
    change potential (resume oracle q middle).2 < potential s.2
    by_cases paused : middle.1 = some none
    · have same : middle.2 = s.2 := (mark_stalled paused).2
      rw [resume,ite_eq_left paused] at live ⊢
      have changed := mark_live live
      have loss := (flank_improves oracle q middle.2).2.resolve_left changed
      exact same ▸ loss
    · rw [resume,ite_eq_right paused] at live ⊢
      exact (central_improves (cap := cap) (width := width) (q := q) old.apart old.valid).2.resolve_left
        (mark_live live)

theorem steps_succ (cap width : Nat) (q : WeightedQuery) (n : Nat) :
    steps cap width q (n+1) = advance cap width q (steps cap width q n) := by
  simp only [steps,Function.iterate_succ_apply']

theorem steps_sound (cap width : Nat) (q : WeightedQuery) (n : Nat) : Sound cap width q (steps cap width q n) := by
  induction n with
  | zero => exact Repeated.start_sound cap width q
  | succ n ih => rw [steps_succ]; exact advance_sound ih

theorem steps_refine (cap width : Nat) (q : WeightedQuery) (n : Nat) :
    List.Forall₂ Refines (Repeated.start cap q).2 (steps cap width q n).2 := by
  induction n with
  | zero => exact List.forall₂_same.mpr (fun r _ => refines_self r)
  | succ n ih =>
    rw [steps_succ]
    exact rows_refine_trans ih (advance_refines (steps_sound cap width q n))

theorem steps_stay {cap width n : Nat} {q : WeightedQuery} {outcome : Option Bool}
    (closed : (steps cap width q n).1 = some outcome) (extra : Nat) :
    steps cap width q (n+extra) = steps cap width q n := by
  induction extra with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,steps_succ,ih,advance_frozen closed]

theorem live_uses_potential (cap width : Nat) (q : WeightedQuery) (n : Nat)
    (live : (steps cap width q n).1 = none) :
    potential (steps cap width q n).2+n ≤ potential (Repeated.start cap q).2 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [steps_succ] at live ⊢
    obtain ⟨before,less⟩ := advance_decreases (steps_sound cap width q n) live
    have prior := ih before
    omega

theorem steps_stop (cap width : Nat) (q : WeightedQuery) (n : Nat)
    (fuel : potential (Repeated.start cap q).2 < n) : (steps cap width q n).1.isSome = true := by
  cases h : (steps cap width q n).1 with
  | some _ => rfl
  | none =>
    have limit := live_uses_potential cap width q n h
    omega

theorem steps_silent {cap width n : Nat} {q : WeightedQuery}
    (closed : (steps cap width q n).1 = some none) :
    Repeated.Stalled cap width q (steps cap width q n).2 ∧
      NoFlankReply (ComponentBands.portfolio cap width) q (steps cap width q n).2 := by
  refine ⟨(steps_sound cap width q n).stalled closed,?_⟩
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [steps_succ] at closed ⊢
    cases before : (steps cap width q n).1 with
    | none =>
      rw [advance_live before] at closed ⊢
      exact resume_stalled closed
    | some outcome =>
      rw [advance_frozen before] at closed ⊢
      exact ih closed

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Combined
