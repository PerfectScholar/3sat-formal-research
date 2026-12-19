import ResidualPhaseChoiceMatchingMessages

/-! Use negative replies even when their region cannot yet be projected.
An unresolved option and its region remain available for later passes. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingFeedback

open Cslib.Logic.PL
open BinaryAffine (Lit)
open MatchingComponents (components dropRow piece piece_mem piece_unique)
open MatchingMessages (Packet answers keys ready erase)

def marked (p : Packet) (x : Lit) : Bool := p.2.contains (x,some false)

def pruneRow (p : Packet) (d : Domain) : Domain :=
  if d.2 == p.1.1.2 then (d.1.filter fun x => !marked p x,d.2) else d

def prune (s : State) (p : Packet) : State := (s.1.map (pruneRow p),s.2)

def removes (p : Packet) : Bool := p.1.1.1.any (marked p)

def useful (s : State) (p : Packet) : Bool := ready s p || removes p

def choose (s : State) : Option Packet :=
  ((keys s).map fun q => (q,answers s q)).find? (useful s)

def reduce (s : State) (p : Packet) : State :=
  if ready s p then erase s p else prune s p

def advance (s : State) : State :=
  if emptyDomain s then s else (choose s).elim s (reduce s)

def rank (s : State) : Nat := s.1.length + (options s.1).length

def sweep (s : State) : State := advance^[rank s] s

def follow (s : State) : Option Bool :=
  let rest := sweep s
  if emptyDomain rest then some true else
    (MatchingMessages.follow rest).orElse fun _ => MatchingMessages.follow s

def run (t rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked t [] then some true else follow (start t rows)

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

theorem chosen_packet {s : State} {p : Packet} (hit : choose s = some p) :
    p.1.1 ∈ s.1 ∧ p.1.2 ∈ components (dropRow s p.1.1) ∧
      p.2 = answers s p.1 ∧ useful s p = true := by
  have good := List.find?_some (l := (keys s).map fun q => (q,answers s q)) (p := useful s) hit
  obtain ⟨q,seen,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
  obtain ⟨d,hd,found⟩ := List.mem_flatMap.mp seen
  obtain ⟨ns,hns,rfl⟩ := List.mem_map.mp found
  exact ⟨hd,hns,rfl,good⟩

theorem prune_row_id (p : Packet) (d : Domain) : (pruneRow p d).2 = d.2 := by
  unfold pruneRow
  split <;> rfl

theorem prune_row_sublist (p : Packet) (d : Domain) : (pruneRow p d).1.Sublist d.1 := by
  unfold pruneRow
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem prune_row_mem {p : Packet} {d : Domain} {x : Lit} :
    x ∈ (pruneRow p d).1 ↔ x ∈ d.1 ∧ (d.2 = p.1.1.2 → marked p x = false) := by
  by_cases same : d.2 = p.1.1.2 <;> simp [pruneRow,same]

theorem prune_unique {s : State} (unique : Unique s) (p : Packet) : Unique (prune s p) := by
  change ((s.1.map (pruneRow p)).map Prod.snd).Nodup
  rw [List.map_map]
  simpa only [Function.comp_def,prune_row_id,Unique] using unique

private theorem marked_answer {s : State} {q : MatchingMessages.Key} {x : Lit}
    (bad : marked (q,answers s q) x = true) :
    MatchingPivot.attempt (piece (MatchingPivot.pin s (q.1,x)) q.2) = some false := by
  have listed : (x,some false) ∈ answers s q := List.contains_iff_mem.mp bad
  rw [MatchingMessages.answers_exact] at listed
  obtain ⟨y,_,eq⟩ := List.mem_map.mp listed
  have same := congrArg Prod.fst eq
  change y = x at same
  subst y
  exact congrArg Prod.snd eq

theorem model_restricts_query {s : State} {q : MatchingMessages.Key} (portal : q.1 ∈ s.1)
    {w : Nat → Lit} (entries : ∀ d ∈ s.1, w d.2 ∈ d.1)
    (links : ∀ d ∈ s.1, ∀ e ∈ s.1, d.2 ≠ e.2 →
      allowed s.2 (offer d (w d.2)) (offer e (w e.2)) = true) :
    Model (piece (MatchingPivot.pin s (q.1,w q.1.2)) q.2) := by
  have source {r : Domain} (hr : r ∈ (piece (MatchingPivot.pin s (q.1,w q.1.2)) q.2).1) :
      ∃ d ∈ s.1, d.2 ≠ q.1.2 ∧ d.2 ∈ q.2 ∧ r = MatchingPivot.trim s.2 (q.1,w q.1.2) d := by
    obtain ⟨mapped,area⟩ := piece_mem.mp hr
    obtain ⟨d,remaining,rfl⟩ := List.mem_map.mp mapped
    obtain ⟨present,away⟩ := FunctionalContract.member_others.mp remaining
    exact ⟨d,present,away,area,rfl⟩
  refine ⟨w,?_,?_⟩
  · intro r hr
    obtain ⟨d,hd,away,_,rfl⟩ := source hr
    exact List.mem_filter.mpr ⟨entries d hd,links q.1 portal d hd away.symm⟩
  · intro r hr t ht different
    obtain ⟨d,hd,_,dn,rfl⟩ := source hr
    obtain ⟨e,he,_,en,rfl⟩ := source ht
    rw [MatchingComponents.piece_allowed dn en]
    exact links d hd e he different

theorem prune_exact {s : State} (unique : Unique s) {q : MatchingMessages.Key} (portal : q.1 ∈ s.1) :
    Model (prune s (q,answers s q)) ↔ Model s := by
  constructor
  · rintro ⟨w,entries,links⟩
    have mapped {d : Domain} (hd : d ∈ s.1) :
        pruneRow (q,answers s q) d ∈ (prune s (q,answers s q)).1 := List.mem_map_of_mem hd
    refine ⟨w,?_,?_⟩
    · intro d hd
      have hx := entries _ (mapped hd)
      rw [prune_row_id] at hx
      exact (prune_row_mem.mp hx).1
    · intro d hd e he diff
      have away : (pruneRow (q,answers s q) d).2 ≠ (pruneRow (q,answers s q) e).2 := by
        simpa only [prune_row_id] using diff
      simpa only [prune,prune_row_id,offer] using links _ (mapped hd) _ (mapped he) away
  · rintro ⟨w,entries,links⟩
    have keeps : marked (q,answers s q) (w q.1.2) = false := by
      apply Bool.eq_false_iff.mpr
      intro rejected
      have no := MatchingPivot.attempt_exact (piece_unique (MatchingPivot.pin_unique unique _) _)
        (marked_answer rejected)
      have impossible : (false : Bool) = true := no.mpr (model_restricts_query portal entries links)
      contradiction
    refine ⟨w,?_,?_⟩
    · intro r hr
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
      rw [prune_row_id]
      exact prune_row_mem.mpr ⟨entries d hd,fun eq => by simpa only [eq] using keeps⟩
    · intro r hr t ht different
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
      rw [prune_row_id,prune_row_id] at different
      simpa only [prune,prune_row_id,offer] using links d hd e he different

private theorem erase_options (s : State) (p : Packet) :
    (options (erase s p).1).Sublist (options s.1) := by
  change (((MatchingMessages.outside s p.1).map (MatchingMessages.trim p)).flatMap
    (fun r => r.1.map (offer r))).Sublist (options s.1)
  rw [List.flatMap_map]
  refine (List.Sublist.flatMap_right _ ?_).trans
    (List.filter_sublist.flatMap (fun r : Domain => r.1.map (offer r)))
  intro r _
  have sameOffer : offer (MatchingMessages.trim p r) = offer r := by
    funext x
    simp only [offer,MatchingMessages.trim_id]
  simpa only [Function.comp_def,sameOffer] using
    (MatchingMessages.trim_sublist p r).map (offer r)

private def rejectOption (p : Packet) (a : Choice) : Bool := a.1 == p.1.1.2 && marked p a.2

private theorem options_prune (s : State) (p : Packet) :
    options (prune s p).1 = (options s.1).filter (fun a => !rejectOption p a) := by
  simp only [prune,options,List.flatMap_map,List.filter_flatMap]
  congr 1
  funext d
  by_cases h : d.2 = p.1.1.2
  · simp [pruneRow,h,rejectOption,List.filter_map,offer,Function.comp_def]
  · have different : (d.2 == p.1.1.2) = false := beq_eq_false_iff_ne.mpr h
    simp [pruneRow,different,rejectOption,List.filter_map,offer,Function.comp_def]

theorem erase_rank_decreases {s : State} {p : Packet} (full : ready s p = true) :
    rank (erase s p) < rank s := by
  have rows := MatchingMessages.erase_decreases full
  have vals := (erase_options s p).length_le
  unfold rank
  omega

theorem prune_rank_decreases {s : State} {p : Packet} (portal : p.1.1 ∈ s.1)
    (hit : removes p = true) : rank (prune s p) < rank s := by
  obtain ⟨x,used,bad⟩ := List.any_eq_true.mp hit
  have strict : (options (prune s p).1).length < (options s.1).length := by
    rw [options_prune]
    exact List.length_filter_lt_length_iff_exists.mpr
      ⟨offer p.1.1 x,offer_mem portal used,by simp [rejectOption,offer,bad]⟩
  simpa only [rank,prune,List.length_map,Nat.add_lt_add_iff_left] using
    Nat.add_lt_add_left strict s.1.length

theorem advance_exact {s : State} (unique : Unique s) :
    Unique (advance s) ∧ (Model (advance s) ↔ Model s) := by
  unfold advance
  split
  · exact ⟨unique,Iff.rfl⟩
  · cases picked : choose s with
    | none => exact ⟨unique,Iff.rfl⟩
    | some p =>
      obtain ⟨q,a⟩ := p
      obtain ⟨portal,locality,proper,_⟩ := chosen_packet picked
      change a = answers s q at proper
      subst a
      change Unique (reduce s (q,answers s q)) ∧ (Model (reduce s (q,answers s q)) ↔ Model s)
      unfold reduce
      split
      · exact ⟨MatchingMessages.erase_unique unique _,MatchingMessages.erase_exact unique portal locality ‹_›⟩
      · exact ⟨prune_unique unique _,prune_exact unique portal⟩

theorem advance_decreases {s : State} (active : emptyDomain s ≠ true) {p : Packet}
    (hit : choose s = some p) : rank (advance s) < rank s := by
  rw [advance,ite_eq_right active,hit]
  change rank (reduce s p) < rank s
  by_cases full : ready s p = true
  · simpa only [reduce,full,ite_true] using erase_rank_decreases full
  · obtain ⟨portal,_,_,good⟩ := chosen_packet hit
    have deletion : removes p = true := by simpa [useful,full] using good
    simpa [reduce,full] using prune_rank_decreases portal deletion

theorem sweep_exact {s : State} (unique : Unique s) : Unique (sweep s) ∧ (Model (sweep s) ↔ Model s) := by
  have iter (n : Nat) (t : State) (ok : Unique t) : Unique (advance^[n] t) ∧ (Model (advance^[n] t) ↔ Model t) := by
    induction n generalizing t with
    | zero => exact ⟨ok,Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      obtain ⟨known,step⟩ := advance_exact ok
      exact ⟨(ih _ known).1,(ih _ known).2.trans step⟩
  exact iter _ s unique

theorem sweep_terminal (s : State) : emptyDomain (sweep s) = true ∨ choose (sweep s) = none := by
  have stable {t : State} (h : emptyDomain t = true ∨ choose t = none) : advance t = t := by
    rcases h with done | none
    · simp [advance,done]
    · simp [advance,none]
  have stop (n : Nat) (t : State) (fuel : rank t ≤ n) :
      emptyDomain (advance^[n] t) = true ∨ choose (advance^[n] t) = none := by
    induction n generalizing t with
    | zero =>
      have bound : t.1.length + (options t.1).length ≤ 0 := fuel
      have nil : t.1 = [] := List.length_eq_zero_iff.mp (by omega)
      exact Or.inr (by simp [choose,keys,nil])
    | succ n ih =>
      by_cases done : emptyDomain t = true ∨ choose t = none
      · rwa [Function.iterate_fixed (stable done)]
      · rw [Function.iterate_succ_apply]
        have active : emptyDomain t ≠ true := fun h => done (Or.inl h)
        cases chosen : choose t with
        | none => exact (done (Or.inr chosen)).elim
        | some p =>
          have small := advance_decreases active chosen
          exact ih _ (by omega)
  exact stop _ s le_rfl

theorem follow_exact {s : State} (unique : Unique s) {b : Bool} (hit : follow s = some b) :
    b = true ↔ ¬ Model s := by
  let rest := sweep s
  obtain ⟨well,law⟩ := sweep_exact unique
  by_cases empty : emptyDomain rest = true
  · have eq : b = true := by simpa [follow,rest,empty] using hit.symm
    have bad : ¬ Model rest := by
      rintro ⟨_,chosen,_⟩
      obtain ⟨d,live,dead⟩ := List.any_eq_true.mp empty
      exact (List.ne_nil_of_mem (chosen d live)) (List.isEmpty_iff.mp dead)
    exact iff_of_true eq (bad ∘ law.mpr)
  · cases prior : MatchingMessages.follow rest with
    | none => exact MatchingMessages.follow_exact unique (by simpa [follow,rest,empty,prior] using hit)
    | some bit =>
      have eq : bit = b := by simpa [follow,rest,empty,prior] using hit
      exact eq ▸ ((MatchingMessages.follow_exact well prior).trans (not_congr law))

theorem run_exact {base : CNF Nat} (width : ∀ r ∈ base,r.length ≤ 2)
    {ns : Clause Nat} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped ns rows) {b : Bool}
    (hit : run (BinaryAffine.summary base ns) rows = some b) :
    b = true ↔ ¬ ChoiceLeaf.Models base rows := by
  let table := BinaryAffine.summary base ns
  have no := BinaryAffine.summary_blocks_iff width (names := ns) (pins := []) (by simp)
  have yes := ChoicePath.unblocked_iff width (names := ns) (pins := []) (by simp)
  by_cases blocked : BinaryAffine.blocked table [] = true
  · have eq : b = true := by simpa [run,table,blocked] using hit.symm
    have unsat : ¬ ChoiceLeaf.Models base rows := fun ⟨a,core,_⟩ =>
      no.mp blocked ⟨a,core,by simp [BoundaryStates.Fits]⟩
    exact ⟨fun _ => unsat,fun _ => eq⟩
  · obtain ⟨a,core,_⟩ := yes.mp (Bool.eq_false_iff.mpr blocked)
    have done : follow (start table rows) = some b := by
      change (if BinaryAffine.blocked table [] then some true else follow (start table rows)) = some b at hit
      rwa [ite_eq_right blocked] at hit
    exact (follow_exact (start_unique table rows) done).trans (not_congr (start_exact width ⟨a,core⟩ scope))

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingFeedback
