import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAlias

/-! Alternate proved units and signed identifications on one family of saved phase tables. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport
open PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 1500000

def count (batch : Batch) : Nat := (Closure.names batch).dedup.length

theorem count_card (batch : Batch) : count batch = (Closure.names batch).toFinset.card := by
  rw [count,← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  simp

private theorem decreases_of_lost {before after : Batch}
    (sub : Closure.names after ⊆ Closure.names before) {v : Nat}
    (live : v ∈ Closure.names before) (lost : v ∉ Closure.names after) :
    count after < count before := by
  rw [count_card,count_card]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun _ h => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp h)),?_⟩
  intro same
  exact lost (List.mem_toFinset.mp (same.symm ▸ List.mem_toFinset.mpr live))

theorem merge_names_subset {b : Batch} {p : Link} (target : p.2.1 ∈ Closure.names b) :
    Closure.names (merge b p) ⊆ Closure.names b := by
  have keep {v : Nat} (h : v ∈ Closure.names b) : (substitution p v).1 ∈ Closure.names b := by
    by_cases hv : v = p.1
    · simpa [substitution,hv] using target
    · simpa [substitution,hv] using h
  intro v hv
  rcases List.mem_append.mp hv with exterior | ports
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp exterior
    obtain ⟨r,hr,used⟩ := List.mem_flatten.mp hl
    obtain ⟨old,previous,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used
    exact keep (List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatten.mpr ⟨old,previous,hx⟩)))
  · obtain ⟨t,ht,listed⟩ := List.mem_flatMap.mp ports
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp listed
    exact keep (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,hr,hx⟩))

theorem merge_decreases {b : Batch} {p : Link} (ready : Ready b) (chosen : Alias.find b = some p) :
    count (merge b p) < count b := by
  obtain ⟨u,v⟩ := find_names chosen
  exact decreases_of_lost (merge_names_subset v) u (dropped (Nat.ne_of_lt (find_sound ready.1 chosen).1))

theorem picked_order {b : Batch} {p : Link} (chosen : Alias.find b = some p) : p.2.1 < p.1 := by
  cases prior : (localPairs b).find? (seenDirect b) with
  | none =>
    have h : (pairs (Closure.names b).dedup).find? (conditional b) = some p := by
      simpa [Alias.find,prior] using chosen
    exact pairs_order (List.mem_of_find?_eq_some h)
  | some q =>
    have eq : q = p := by simpa [Alias.find,prior] using chosen
    subst q
    obtain ⟨_,_,candidate⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some prior)
    exact pairs_order candidate

theorem compact_decreases {b : Batch} (ready : Ready b) (nonempty : learn b ≠ []) :
    count (compact b) < count b := by
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ nonempty
  have live := Closure.learned_names ready hl
  by_cases clash : FloodClosure.collision (learn b) = true
  · have empty : compact b = ([[]],[]) := by simp [compact,clash]
    rw [empty]
    exact decreases_of_lost (by simp [Closure.names]) live (by simp [Closure.names])
  have no : (learn b).isEmpty = false := Bool.eq_false_iff.mpr fun h => nonempty (List.isEmpty_iff.mp h)
  have same : compact b = restrict b (learn b) := by simp [compact,clash,no]
  rw [same]
  exact decreases_of_lost (Closure.restrict_names_sublist b (learn b)).subset live
    (Closure.restrict_forgets b (learn b) (List.mem_map_of_mem hl))

/-- One priority rule, with absence of a successor certifying that both passes are exhausted. -/
def next (b : Batch) : Option Batch :=
  let pins := learn b
  if pins.isEmpty then (Alias.find b).map (merge b)
  else some (if FloodClosure.collision pins then ([[]],[]) else restrict b pins)

theorem next_empty {b : Batch} (quiet : learn b = []) :
    next b = (Alias.find b).map (merge b) := by simp [next,quiet]

theorem next_compact {b : Batch} (live : learn b ≠ []) : next b = some (compact b) := by
  have no : (learn b).isEmpty = false := Bool.eq_false_iff.mpr fun h => live (List.isEmpty_iff.mp h)
  simp [next,compact,no]

theorem next_none (b : Batch) : next b = none ↔ learn b = [] ∧ Alias.find b = none := by
  by_cases quiet : learn b = []
  · simp [next_empty quiet,quiet]
  · simp [next_compact quiet,quiet]

theorem next_spec {b a : Batch} (ready : Ready b) (found : next b = some a) :
    Ready a ∧ ((∃ w, Model a w) ↔ ∃ w, Model b w) ∧ count a < count b := by
  by_cases quiet : learn b = []
  · obtain ⟨p,chosen,rfl⟩ := Option.map_eq_some_iff.mp ((next_empty quiet).symm.trans found)
    obtain ⟨order,sound⟩ := find_sound ready.1 chosen
    exact ⟨merge_ready ready (Nat.ne_of_lt order),merge_exact ready (Nat.ne_of_lt order) sound,
      merge_decreases ready chosen⟩
  have h : compact b = a := Option.some.inj ((next_compact quiet).symm.trans found)
  subst a
  exact ⟨(compact_spec ready).1,(compact_spec ready).2,compact_decreases ready quiet⟩

abbrev State := Bool × Batch

def tick (s : State) : State :=
  if s.1 then s else
    match next s.2 with
    | none => (true,s.2)
    | some a => (false,a)

def close (b : Batch) : Batch := (tick^[count b + 1] (false,b)).2

private def advance (b : Batch) : Batch := (next b).getD b

private theorem advance_spec {b : Batch} (ready : Ready b) :
    Ready (advance b) ∧ ((∃ w, Model (advance b) w) ↔ ∃ w, Model b w) := by
  cases h : next b with
  | none => simpa [advance,h] using ready
  | some a =>
    obtain ⟨r,s,_⟩ := next_spec ready h
    simpa [advance,h] using And.intro r s

private theorem advance_idle {b : Batch} (h : next b = none) (n : Nat) :
    advance^[n] b = b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [advance,h]

private theorem tick_view {s : State} (sound : s.1 = true → next s.2 = none) :
    (tick s).2 = advance s.2 ∧ ((tick s).1 = true → next (tick s).2 = none) := by
  by_cases h : s.1 = true
  · simp [tick,h,sound h,advance]
  · cases f : next s.2 <;> simp [tick,h,advance,f]

private theorem iterate_view (b : Batch) (n : Nat) :
    let s := tick^[n] (false,b)
    s.2 = advance^[n] b ∧ (s.1 = true → next s.2 = none) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨(tick_view ih.2).1.trans (congrArg advance ih.1),(tick_view ih.2).2⟩

private theorem iterate_spec {b : Batch} (ready : Ready b) (n : Nat) :
    Ready (advance^[n] b) ∧ ((∃ w, Model (advance^[n] b) w) ↔ ∃ w, Model b w) := by
  induction n with
  | zero => exact ⟨ready,Iff.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨r,s⟩ := advance_spec ih.1
    exact ⟨r,s.trans ih.2⟩

private theorem stops {b : Batch} {n : Nat} (ready : Ready b) (fuel : count b < n) :
    next (advance^[n] b) = none := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    cases h : next b with
    | none => simpa only [advance_idle h] using h
    | some a =>
      have proceed := next_spec ready h
      rw [Function.iterate_succ_apply]
      change next (advance^[n] ((next b).getD b)) = none
      rw [h,Option.getD_some]
      exact ih proceed.1 (by have dec := proceed.2.2; omega)

theorem close_spec {b : Batch} (ready : Ready b) :
    Ready (close b) ∧ ((∃ w, Model (close b) w) ↔ ∃ w, Model b w) ∧
      learn (close b) = [] ∧ Alias.find (close b) = none := by
  have view : close b = advance^[count b + 1] b := (iterate_view b _).1
  rw [view]
  obtain ⟨r,s⟩ := iterate_spec ready (count b + 1)
  exact ⟨r,s,(next_none _).mp (stops ready (Nat.lt_succ_self _))⟩

theorem close_of_one {b a : Batch} (step : next b = some a) (done : next a = none) :
    close b = a := by
  change (tick^[count b+1] (false,b)).2 = a
  rw [(iterate_view b _).1,Function.iterate_succ_apply]
  have ha : advance b = a := by simp [advance,step]
  rw [ha,advance_idle done]

theorem close_of_two {b a c : Batch} (step : next b = some a) (follow : next a = some c)
    (done : next c = none) (positive : 0 < count b) : close b = c := by
  change (tick^[count b+1] (false,b)).2 = c
  rw [(iterate_view b _).1,Function.iterate_succ_apply]
  have ha : advance b = a := by simp [advance,step]
  have hc : advance a = c := by simp [advance,follow]
  rw [ha]
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [eq,Function.iterate_succ_apply,hc,advance_idle done]

def afterMerge (held width : Nat) (b : Batch) : Option Bool :=
  (Tables.decide held width b).orElse fun _ => Tables.decide held width (close b)

def withAliases (held width : Nat) (b : Batch) : Option Bool :=
  (Alias.find b).bind fun p => afterMerge held width (merge b p)

def atClosure (held width : Nat) (b : Batch) : Option Bool :=
  (Tables.decide held width b).orElse fun _ => withAliases held width b

def afterFirst (held width : Nat) (b : Batch) : Option Bool :=
  (Tables.decide held width b).orElse fun _ => atClosure held width (Closure.close b)

def decide (held width : Nat) (b : Batch) : Option Bool :=
  (Tables.decide held width b).orElse fun _ => afterFirst held width (compact b)

theorem after_merge_exact {held width : Nat} {b : Batch} {out : Bool} (ready : Ready b)
    (found : afterMerge held width b = some out) : out = true ↔ ∃ a, Model b a := by
  cases h : Tables.decide held width b with
  | none =>
    obtain ⟨r,s,_⟩ := close_spec ready
    exact (Tables.decide_exact r (by simpa [afterMerge,h] using found)).trans s
  | some q =>
    have same : q = out := by simpa [afterMerge,h] using found
    exact same ▸ Tables.decide_exact ready h

theorem with_aliases_exact {held width : Nat} {b : Batch} {out : Bool} (ready : Ready b)
    (found : withAliases held width b = some out) : out = true ↔ ∃ a, Model b a := by
  obtain ⟨p,picked,answer⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨order,sound⟩ := Alias.find_sound ready.1 picked
  exact (after_merge_exact (merge_ready ready (Nat.ne_of_lt order)) answer).trans
    (merge_exact ready (Nat.ne_of_lt order) sound)

theorem at_closure_exact {held width : Nat} {b : Batch} {out : Bool} (ready : Ready b)
    (found : atClosure held width b = some out) : out = true ↔ ∃ a, Model b a := by
  cases h : Tables.decide held width b with
  | none => exact with_aliases_exact ready (by simpa [atClosure,h] using found)
  | some q =>
    have same : q = out := by simpa [atClosure,h] using found
    exact same ▸ Tables.decide_exact ready h

theorem after_exact {held width : Nat} {b : Batch} {out : Bool} (ready : Ready b)
    (found : afterFirst held width b = some out) : out = true ↔ ∃ a, Model b a := by
  cases h : Tables.decide held width b with
  | none =>
    obtain ⟨r,s,_⟩ := Closure.close_spec ready
    exact (at_closure_exact r (by simpa [afterFirst,h] using found)).trans s
  | some q =>
    have same : q = out := by simpa [afterFirst,h] using found
    exact same ▸ Tables.decide_exact ready h

theorem decide_exact {held width : Nat} {b : Batch} {out : Bool} (ready : Ready b)
    (found : decide held width b = some out) : out = true ↔ ∃ a, Model b a := by
  cases h : Tables.decide held width b with
  | none =>
    obtain ⟨r,s⟩ := compact_spec ready
    exact (after_exact r (by simpa [decide,h] using found)).trans s
  | some q =>
    have same : q = out := by simpa [decide,h] using found
    exact same ▸ Tables.decide_exact ready h

theorem decide_retains {held width : Nat} {b : Batch} {out : Bool}
    (h : Alias.decide held width b = some out) : decide held width b = some out := by
  cases first : Tables.decide held width b with
  | some q => simpa [Alias.decide,decide,first] using h
  | none =>
    cases second : Tables.decide held width (compact b) with
    | some q => simpa [Alias.decide,Alias.afterFirst,decide,afterFirst,first,second] using h
    | none =>
      let closed := Closure.close (compact b)
      have earlier : Alias.atClosure held width closed = some out := by
        simpa [Alias.decide,Alias.afterFirst,first,second,closed] using h
      have eq : decide held width b = atClosure held width closed := by simp [decide,afterFirst,first,second,closed]
      rw [eq]
      cases broad : Tables.decide held width closed with
      | some q => simpa [Alias.atClosure,atClosure,broad] using earlier
      | none =>
        have last : Alias.withAlias held width closed = some out := by simpa [Alias.atClosure,broad] using earlier
        obtain ⟨p,picked,answer⟩ := Option.bind_eq_some_iff.mp last
        simp [atClosure,broad,withAliases,picked,afterMerge,answer]

def attempt (rankCap phaseCap held width : Nat) (s : Mixed) : Option Bool :=
  (collect rankCap phaseCap s).bind (decide held width)

theorem attempt_exact {rankCap phaseCap held width : Nat} {s : Mixed} {b : Bool}
    (found : attempt rankCap phaseCap held width s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨batch,collected,answer⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ready,law⟩ := collect_spec collected
  exact (decide_exact ready answer).trans law

theorem attempt_retains {rankCap phaseCap held width : Nat} {s : Mixed} {b : Bool}
    (h : Alias.attempt rankCap phaseCap held width s = some b) :
    attempt rankCap phaseCap held width s = some b := by
  obtain ⟨batch,collected,answer⟩ := Option.bind_eq_some_iff.mp h
  simp [attempt,collected,decide_retains answer]

def solveMixed (rankCap phaseCap held width : Nat) (s : Mixed) : Option Bool :=
  (AffineRelativeBasis.solveRank rankCap s).orElse fun _ => attempt rankCap phaseCap held width s

theorem solve_mixed_exact {k cap held width : Nat} {s : Mixed} {b : Bool}
    (found : solveMixed k cap held width s = some b) : b = true ↔ Satisfiable s := by
  cases prior : AffineRelativeBasis.solveRank k s with
  | none => exact attempt_exact (by simpa [solveMixed,prior] using found)
  | some a =>
    have eq : a = b := by simpa [solveMixed,prior] using found
    exact eq ▸ AffineRelativeBasis.solveRank_exact prior

def solveCNF (rankCap phaseCap held width : Nat) (f : CNF Nat) : Option Bool :=
  (Affine.compile f).bind (solveMixed rankCap phaseCap held width)

theorem solve_cnf_exact {k cap held width : Nat} {f : CNF Nat} {b : Bool}
    (found : solveCNF k cap held width f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨s,compiled,answer⟩ := Option.bind_eq_some_iff.mp found
  exact (solve_mixed_exact answer).trans (Affine.compile_exact compiled)

def fromSAT (rankCap phaseCap held width cap oldCap : Nat) (f : CNF Nat) : Option Bool :=
  (Horn.fromSAT cap oldCap f).orElse fun _ => solveCNF rankCap phaseCap held width f

theorem from_sat_exact {k phases held width cap oldCap : Nat} {f : CNF Nat} {b : Bool}
    (found : fromSAT k phases held width cap oldCap f = some b) : b = true ↔ f.Satisfiable := by
  cases prior : Horn.fromSAT cap oldCap f with
  | none => exact solve_cnf_exact (by simpa [fromSAT,prior] using found)
  | some a =>
    have eq : a = b := by simpa [fromSAT,prior] using found
    exact eq ▸ Horn.from_sat_exact prior

theorem preserves_answer {k phases held width cap oldCap : Nat} {f : CNF Nat} {b : Bool}
    (old : Alias.fromSAT k phases held width cap oldCap f = some b) :
    fromSAT k phases held width cap oldCap f = some b := by
  cases prior : Horn.fromSAT cap oldCap f with
  | some a => simpa [Alias.fromSAT,fromSAT,prior] using old
  | none =>
    have viaRank : Alias.solveCNF k phases held width f = some b := by
      simpa [Alias.fromSAT,prior] using old
    obtain ⟨s,compiled,priorMixed⟩ := Option.bind_eq_some_iff.mp viaRank
    cases global : AffineRelativeBasis.solveRank k s with
    | some a =>
      have eq : a = b := by simpa [Alias.solveMixed,global] using priorMixed
      simp [fromSAT,prior,solveCNF,compiled,solveMixed,global,eq]
    | none =>
      have oldLocal : Alias.attempt k phases held width s = some b := by
        simpa [Alias.solveMixed,global] using priorMixed
      simp [fromSAT,prior,solveCNF,compiled,solveMixed,global,attempt_retains oldLocal]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

