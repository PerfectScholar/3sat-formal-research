import ResidualPhaseChoiceMatchingFeedback

/-! Refuted local replies can rule out a pair of separator offers although
both offers survive separately. Share a component catalogue across offers,
and store only refuted local domain lists in each component's cache. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingPairFeedback

open Cslib.Logic.PL
open BinaryAffine (Lit)
open MatchingComponents (components piece piece_mem piece_unique dropRow)

abbrev Boundary := Domain × Domain

def boundaries (s : State) : List Boundary :=
  s.1.flatMap fun d => ((s.1.filter fun e => decide (d.2 < e.2)).map (d,·))

def exterior (s : State) (b : Boundary) : State := dropRow (dropRow s b.1) b.2

def pieces (s : State) (b : Boundary) : List State :=
  let rest := exterior s b
  (components rest).map (piece rest)

def pairs (rel : Relation) (b : Boundary) : Relation :=
  b.1.1.flatMap fun x =>
    (b.2.1.filter fun y => allowed rel (offer b.1 x) (offer b.2 y)).map
      fun y => (offer b.1 x,offer b.2 y)

def restrictRow (rel : Relation) (e : Edge) (d : Domain) : Domain :=
  (d.1.filter (fun x => allowed rel e.1 (offer d x) && allowed rel e.2 (offer d x)),d.2)

def query (rel : Relation) (region : State) (e : Edge) : List Domain :=
  region.1.map (restrictRow rel e)

def catalogue (rel : Relation) (es : Relation) (region : State) : List (List Domain) :=
  (es.map (query rel region)).dedup

def negative (rel : Relation) (es : Relation) (region : State) : List (List Domain) :=
  (catalogue rel es region).filter (fun ds => MatchingPivot.attempt (ds,region.2) == some false)

def rejected (rel : Relation) (es : Relation) (region : State) : Relation :=
  let cache := negative rel es region
  es.filter (fun e => cache.contains (query rel region e))

def localBans (s : State) (b : Boundary) : Relation :=
  let es := pairs s.2 b
  (pieces s b).flatMap (rejected s.2 es)

def bans (s : State) : Relation := (boundaries s).flatMap (localBans s)

def keep (ban : Relation) (e : Edge) : Bool :=
  !(ban.contains e || ban.contains (e.2,e.1))

def step (s : State) : State :=
  let ban := bans s
  (s.1,s.2.filter (keep ban))

def sweep (s : State) : State := step^[s.2.length] s

def follow (s : State) : Option Bool :=
  let rest := sweep s
  (MatchingFeedback.follow rest).orElse fun _ => MatchingFeedback.follow s

def run (t rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked t [] then some true else follow (start t rows)

set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

theorem boundary_live {s : State} {b : Boundary} (h : b ∈ boundaries s) :
    b.1 ∈ s.1 ∧ b.2 ∈ s.1 ∧ b.1.2 < b.2.2 := by
  obtain ⟨d,hd,hit⟩ := List.mem_flatMap.mp h
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hit
  obtain ⟨he,order⟩ := List.mem_filter.mp he
  exact ⟨hd,he,of_decide_eq_true order⟩

theorem piece_from_exterior {s r : State} {b : Boundary} (hr : r ∈ pieces s b) :
    ∃ ns ∈ components (exterior s b), r = piece (exterior s b) ns := by
  obtain ⟨ns,hn,rfl⟩ := List.mem_map.mp hr
  exact ⟨ns,hn,rfl⟩

theorem catalogue_bound (rel : Relation) (es : Relation) (region : State) :
    (catalogue rel es region).length ≤ es.length := by
  simpa [catalogue] using (List.dedup_sublist (es.map (query rel region))).length_le

theorem rejected_iff {rel : Relation} {es : Relation} {region : State} {e : Edge} :
    e ∈ rejected rel es region ↔
      e ∈ es ∧ MatchingPivot.attempt (query rel region e,region.2) = some false := by
  constructor
  · intro h
    obtain ⟨present,cached⟩ := List.mem_filter.mp h
    obtain ⟨_,result⟩ := List.mem_filter.mp (List.contains_iff_mem.mp cached)
    exact ⟨present,beq_iff_eq.mp result⟩
  · rintro ⟨present,result⟩
    have known : query rel region e ∈ catalogue rel es region :=
      List.mem_dedup.mpr (List.mem_map_of_mem present)
    exact List.mem_filter.mpr ⟨present,List.contains_iff_mem.mpr
      (List.mem_filter.mpr ⟨known,beq_iff_eq.mpr result⟩)⟩

private theorem exterior_mem {s : State} {b : Boundary} {d : Domain} :
    d ∈ (exterior s b).1 ↔ (d ∈ s.1 ∧ d.2 ≠ b.1.2) ∧ d.2 ≠ b.2.2 := by
  simp only [exterior,dropRow,FunctionalContract.member_others]

private theorem exterior_unique {s : State} (unique : Unique s) (b : Boundary) :
    Unique (exterior s b) :=
  ((List.filter_sublist.trans (List.filter_sublist (l := s.1))).map Prod.snd).nodup unique

private theorem restrict_unique {rel : Relation} {region : State} (unique : Unique region) (e : Edge) :
    Unique (query rel region e,region.2) := by
  change ((region.1.map (restrictRow rel e)).map Prod.snd).Nodup
  simpa only [List.map_map,Function.comp_def,restrictRow,Unique] using unique

theorem restricts_to_local_pair {s : State} {b : Boundary} {ns : MatchingComponents.Names}
    (live : b.1 ∈ s.1 ∧ b.2 ∈ s.1)
    {w : Nat → Lit} (entries : ∀ d ∈ s.1, w d.2 ∈ d.1)
    (links : ∀ d ∈ s.1, ∀ e ∈ s.1, d.2 ≠ e.2 →
      allowed s.2 (offer d (w d.2)) (offer e (w e.2)) = true) :
    let r := piece (exterior s b) ns
    Model (query s.2 r (offer b.1 (w b.1.2),offer b.2 (w b.2.2)),r.2) := by
  let r := piece (exterior s b) ns
  let boundary : Edge := (offer b.1 (w b.1.2),offer b.2 (w b.2.2))
  change Model (query s.2 r boundary,r.2)
  have original {d : Domain} (hd : d ∈ r.1) :
      ((d ∈ s.1 ∧ d.2 ≠ b.1.2) ∧ d.2 ≠ b.2.2) ∧ d.2 ∈ ns := by
    obtain ⟨inside,tag⟩ := piece_mem.mp hd
    exact ⟨exterior_mem.mp inside,tag⟩
  refine ⟨w,?_,?_⟩
  · intro d hd
    change d ∈ r.1.map (restrictRow s.2 boundary) at hd
    obtain ⟨source,rowLive,same⟩ := List.mem_map.mp hd
    subst d
    obtain ⟨⟨⟨used,left⟩,right⟩,_⟩ := original rowLive
    exact List.mem_filter.mpr ⟨entries source used,Bool.and_eq_true_iff.mpr
      ⟨links _ live.1 _ used left.symm,links _ live.2 _ used right.symm⟩⟩
  · intro d hd e he apart
    change d ∈ r.1.map (restrictRow s.2 boundary) at hd
    change e ∈ r.1.map (restrictRow s.2 boundary) at he
    obtain ⟨first,firstLive,sameFirst⟩ := List.mem_map.mp hd
    obtain ⟨second,secondLive,sameSecond⟩ := List.mem_map.mp he
    subst d
    subst e
    obtain ⟨⟨⟨dUsed,_⟩,_⟩,dn⟩ := original firstLive
    obtain ⟨⟨⟨eUsed,_⟩,_⟩,en⟩ := original secondLive
    rw [MatchingComponents.piece_allowed dn en]
    simpa only [restrictRow,offer,exterior,dropRow] using links first dUsed second eUsed apart

private theorem pairs_view {rel : Relation} {b : Boundary} {e : Edge} (hit : e ∈ pairs rel b) :
    e.1.1 = b.1.2 ∧ e.2.1 = b.2.2 := by
  obtain ⟨x,_,selected⟩ := List.mem_flatMap.mp hit
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp selected
  exact ⟨rfl,rfl⟩

theorem boundary_offer_rows {rel : Relation} {b : Boundary} {e : Edge} (hit : e ∈ pairs rel b) :
    e.1.1 = b.1.2 ∧ e.2.1 = b.2.2 :=
  pairs_view hit

theorem query_unique {s : State} (unique : Unique s) {b : Boundary} {r : State}
    (inPiece : r ∈ pieces s b) (e : Edge) :
    Unique (query s.2 r e,s.2) := by
  obtain ⟨ns,_,rfl⟩ := piece_from_exterior inPiece
  exact restrict_unique (piece_unique (exterior_unique unique b) ns) e

theorem selected_pair_not_banned {s : State} (unique : Unique s)
    {w : Nat → Lit} (entries : ∀ d ∈ s.1, w d.2 ∈ d.1)
    (links : ∀ d ∈ s.1, ∀ e ∈ s.1, d.2 ≠ e.2 →
      allowed s.2 (offer d (w d.2)) (offer e (w e.2)) = true)
    {d e : Domain} (hd : d ∈ s.1) (he : e ∈ s.1) :
    (offer d (w d.2),offer e (w e.2)) ∉ bans s := by
  intro hit
  obtain ⟨b,hb,hban⟩ := List.mem_flatMap.mp hit
  obtain ⟨r,hr,negativeHere⟩ := List.mem_flatMap.mp hban
  obtain ⟨used,rejects⟩ := rejected_iff.mp negativeHere
  obtain ⟨liveFirst,liveSecond,_⟩ := boundary_live hb
  obtain ⟨first,second⟩ := pairs_view used
  obtain (rfl : d = b.1) := eq_of_id unique hd liveFirst first
  obtain (rfl : e = b.2) := eq_of_id unique he liveSecond second
  obtain ⟨ns,_,rfl⟩ := piece_from_exterior hr
  have localUnique := piece_unique (exterior_unique unique b) ns
  have law := MatchingPivot.attempt_exact (restrict_unique localUnique _) rejects
  exact Bool.false_ne_true (law.mpr (restricts_to_local_pair ⟨liveFirst,liveSecond⟩ entries links))

theorem step_unique {s : State} (unique : Unique s) : Unique (step s) := unique

theorem filter_bans_exact (s : State) (ban : Relation)
    (safe : ∀ w : Nat → Lit, (∀ d ∈ s.1, w d.2 ∈ d.1) →
      (∀ d ∈ s.1, ∀ e ∈ s.1, d.2 ≠ e.2 → allowed s.2 (offer d (w d.2)) (offer e (w e.2)) = true) →
      ∀ d ∈ s.1, ∀ e ∈ s.1, (offer d (w d.2),offer e (w e.2)) ∉ ban) :
    Model (s.1,s.2.filter (keep ban)) ↔ Model s := by
  constructor
  · rintro ⟨w,entries,links⟩
    refine ⟨w,entries,?_⟩
    intro d hd e he apart
    have both := Bool.and_eq_true_iff.mp (links d hd e he apart)
    have first := (List.mem_filter.mp (List.contains_iff_mem.mp both.1)).1
    have second := (List.mem_filter.mp (List.contains_iff_mem.mp both.2)).1
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr first,List.contains_iff_mem.mpr second⟩
  · rintro ⟨w,entries,links⟩
    refine ⟨w,entries,?_⟩
    intro d hd e he apart
    have both := Bool.and_eq_true_iff.mp (links d hd e he apart)
    have first := safe w entries links d hd e he
    have second := safe w entries links e he d hd
    have keepFirst : keep ban (offer d (w d.2),offer e (w e.2)) = true := by
      simp [keep,first,second]
    have keepSecond : keep ban (offer e (w e.2),offer d (w d.2)) = true := by
      simp [keep,first,second]
    exact Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.contains_iff_mem.mp both.1,keepFirst⟩),
       List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.contains_iff_mem.mp both.2,keepSecond⟩)⟩

theorem step_exact {s : State} (unique : Unique s) : Model (step s) ↔ Model s :=
  filter_bans_exact s (bans s) (fun _ entries links _ hd _ he => selected_pair_not_banned unique entries links hd he)

theorem step_sublist (s : State) : (step s).2.Sublist s.2 := List.filter_sublist

theorem step_decreases {s : State} (active : step s ≠ s) : (step s).2.length < s.2.length := by
  apply lt_of_le_of_ne (step_sublist s).length_le
  intro eq
  exact active (Prod.ext rfl ((step_sublist s).eq_of_length eq))

theorem sweep_exact {s : State} (unique : Unique s) :
    Unique (sweep s) ∧ (Model (sweep s) ↔ Model s) := by
  have iter (n : Nat) (t : State) (well : Unique t) :
      Unique (step^[n] t) ∧ (Model (step^[n] t) ↔ Model t) := by
    induction n generalizing t with
    | zero => exact ⟨well,Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      obtain ⟨bound,law⟩ := ih _ (step_unique well)
      exact ⟨bound,law.trans (step_exact well)⟩
  exact iter _ s unique

theorem sweep_fixed (s : State) : step (sweep s) = sweep s := by
  have fixed (n : Nat) (t : State) (fuel : t.2.length ≤ n) :
      step (step^[n] t) = step^[n] t := by
    induction n generalizing t with
    | zero =>
      have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fuel)
      exact Prod.ext rfl (by simp [step,nil])
    | succ n ih =>
      by_cases same : step t = t
      · rw [Function.iterate_fixed same,same]
      · rw [Function.iterate_succ_apply]
        have small := step_decreases same
        exact ih _ (by omega)
  exact fixed _ s le_rfl

theorem fixed_has_no_bans {s : State} (stable : step s = s) : bans s = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e banned
  obtain ⟨b,_,found⟩ := List.mem_flatMap.mp banned
  obtain ⟨r,_,localHit⟩ := List.mem_flatMap.mp found
  obtain ⟨candidate,_⟩ := rejected_iff.mp localHit
  obtain ⟨x,_,xs⟩ := List.mem_flatMap.mp candidate
  obtain ⟨y,kept,rfl⟩ := List.mem_map.mp xs
  have prior := (List.mem_filter.mp kept).2
  have seen := List.contains_iff_mem.mp ((Bool.and_eq_true_iff.mp prior).1)
  have after : (offer b.1 x,offer b.2 y) ∈ (step s).2 := by rwa [stable]
  have keptAfter : keep (bans s) (offer b.1 x,offer b.2 y) = true :=
    (List.mem_filter.mp after).2
  simp [keep,banned] at keptAfter

theorem follow_exact {s : State} (unique : Unique s) {b : Bool} (hit : follow s = some b) :
    b = true ↔ ¬ Model s := by
  obtain ⟨well,law⟩ := sweep_exact unique
  cases h : MatchingFeedback.follow (sweep s) with
  | none => exact MatchingFeedback.follow_exact unique (by simpa [follow,h] using hit)
  | some bit =>
    have eq : bit = b := by simpa [follow,h] using hit
    exact eq ▸ (MatchingFeedback.follow_exact well h).trans (not_congr law)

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

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingPairFeedback
