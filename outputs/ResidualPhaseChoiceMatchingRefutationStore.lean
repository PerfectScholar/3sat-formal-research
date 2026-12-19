import ResidualPhaseChoiceMatchingRelaxation

/-! Keep previously refuted domain lists in one store for the whole pair
sweep. A query is interpreted against the current global relation, which
only loses edges during the sweep. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingRefutationStore

open Cslib.Logic.PL
open BinaryAffine (Lit)
open MatchingPairFeedback (Boundary boundaries pieces pairs query keep)

abbrev Query := List Domain
abbrev Request := Edge × Query
abbrev Store := List Query
abbrev Frame := State × Store

def requestsAt (s : State) (b : Boundary) : List Request :=
  let es := pairs s.2 b
  (pieces s b).flatMap fun r => es.map fun e => (e,query s.2 r e)

def requests (s : State) : List Request := (boundaries s).flatMap (requestsAt s)

def catalogue (rs : List Request) : List Query := (rs.map Prod.snd).dedup

def covers (old new : Query) : Bool := old.all fun d => new.any (MatchingRelaxation.rowNarrows d)

def recalled (store : Store) (q : Query) : Bool := store.any fun old => covers old q

def trial (rel : Relation) (q : Query) : Bool :=
  if MatchingRelaxation.refutes (q,rel) then true else MatchingPivot.attempt (q,rel) == some false

def visit (rel : Relation) (store : Store) (q : Query) : Store :=
  if recalled store q then store else if trial rel q then q :: store else store

def harvest (rel : Relation) (store : Store) (qs : List Query) : Store :=
  qs.foldl (visit rel) store

def banned (store : Store) (rs : List Request) : Relation :=
  (rs.filter fun r => recalled store r.2).map Prod.fst

def applyBans (s : State) (ban : Relation) : State := (s.1,s.2.filter (keep ban))

def advance (f : Frame) : Frame :=
  let rs := requests f.1
  let updated := harvest f.1.2 f.2 (catalogue rs)
  (applyBans f.1 (banned updated rs),updated)

def sweep (s : State) : Frame := advance^[s.2.length] (s,[])

def follow (s : State) : Option Bool :=
  (MatchingRelaxation.follow (sweep s).1).orElse fun _ => MatchingRelaxation.follow s

def run (t rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked t [] then some true else follow (start t rows)

def Valid (rel : Relation) (store : Store) : Prop := ∀ q ∈ store, ¬ Model (q,rel)

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem request_origin {s : State} {r : Request} (seen : r ∈ requests s) :
    ∃ b ∈ boundaries s, ∃ p ∈ pieces s b, r.1 ∈ pairs s.2 b ∧ r.2 = query s.2 p r.1 := by
  obtain ⟨b,hb,here⟩ := List.mem_flatMap.mp seen
  obtain ⟨p,hp,picked⟩ := List.mem_flatMap.mp here
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp picked
  exact ⟨b,hb,p,hp,he,rfl⟩

theorem request_edge_live {s : State} {r : Request} (seen : r ∈ requests s) : r.1 ∈ s.2 := by
  obtain ⟨b,_,p,_,present,_⟩ := request_origin seen
  obtain ⟨x,_,ys⟩ := List.mem_flatMap.mp present
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp ys
  have ok := (List.mem_filter.mp hy).2
  rw [← eq]
  exact List.contains_iff_mem.mp ((Bool.and_eq_true_iff.mp ok).1)

theorem covers_exact {old new : Query} :
    covers old new = true ↔ ∀ d ∈ old, ∃ e ∈ new, e.2 = d.2 ∧ e.1 ⊆ d.1 := by
  simp only [covers,MatchingRelaxation.rowNarrows,List.all_eq_true,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem]
  rfl

theorem covers_self (q : Query) : covers q q = true :=
  covers_exact.mpr (fun d hd => ⟨d,hd,rfl,fun _ h => h⟩)

theorem recalled_sound {rel : Relation} {store : Store} (valid : Valid rel store)
    {q : Query} (hit : recalled store q = true) : ¬ Model (q,rel) := by
  obtain ⟨old,present,tight⟩ := List.any_eq_true.mp hit
  exact valid old present ∘ MatchingRelaxation.stronger_model
    ⟨covers_exact.mp tight,fun _ h => h⟩

theorem trial_sound {rel : Relation} {q : Query} (unique : Unique (q,rel)) (hit : trial rel q = true) :
    ¬ Model (q,rel) := by
  unfold trial at hit
  split at hit
  · exact MatchingRelaxation.refutes_sound unique ‹_›
  · have reply := beq_iff_eq.mp hit
    exact fun yes => Bool.false_ne_true ((MatchingPivot.attempt_exact unique reply).mpr yes)

theorem visit_reuses {rel : Relation} {store : Store} {q : Query} (hit : recalled store q = true) :
    visit rel store q = store := by simp [visit,hit]

theorem visit_extends (rel : Relation) (store : Store) (q : Query) : store ⊆ visit rel store q := by
  intro x hx
  unfold visit
  split
  · exact hx
  · split
    · exact List.mem_cons_of_mem _ hx
    · exact hx

theorem harvest_extends (rel : Relation) (store : Store) (qs : List Query) : store ⊆ harvest rel store qs := by
  induction qs generalizing store with
  | nil => exact fun _ h => h
  | cons q rest ih =>
    exact fun x h => ih (visit rel store q) (visit_extends rel store q h)

theorem harvest_valid {rel : Relation} {store : Store} (valid : Valid rel store)
    {qs : List Query} (unique : ∀ q ∈ qs, Unique (q,rel)) :
    Valid rel (harvest rel store qs) := by
  induction qs generalizing store with
  | nil => exact valid
  | cons q rest ih =>
    apply ih _ (fun x hx => unique x (List.mem_cons_of_mem _ hx))
    unfold visit
    split
    · exact valid
    · split
      · have checked := trial_sound (unique q (List.mem_cons_self ..)) ‹trial rel q = true›
        intro x hx
        rcases List.mem_cons.mp hx with rfl | old
        · exact checked
        · exact valid x old
      · exact valid

theorem harvest_changed {rel : Relation} {store : Store} {qs : List Query}
    (changed : harvest rel store qs ≠ store) : ∃ q ∈ qs, q ∈ harvest rel store qs := by
  induction qs generalizing store with
  | nil => exact (changed rfl).elim
  | cons q rest ih =>
    change harvest rel (visit rel store q) rest ≠ store at changed
    by_cases same : visit rel store q = store
    · obtain ⟨x,inRest,inResult⟩ := ih (by simpa only [same] using changed)
      refine ⟨x,List.mem_cons_of_mem _ inRest,?_⟩
      change x ∈ harvest rel (visit rel store q) rest
      simpa only [same] using inResult
    · have added : q ∈ visit rel store q := by
        unfold visit
        split
        · exact (same (visit_reuses ‹_›)).elim
        · split
          · exact List.mem_cons_self ..
          · exact (same (by simp [visit,‹recalled store q ≠ true›,‹trial rel q ≠ true›])).elim
      exact ⟨q,List.mem_cons_self ..,harvest_extends rel (visit rel store q) rest added⟩

theorem request_catalogue_unique {s : State} (unique : Unique s) {q : Query}
    (listed : q ∈ catalogue (requests s)) : Unique (q,s.2) := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp listed)
  obtain ⟨b,_,p,hp,_,eq⟩ := request_origin hr
  rw [eq]
  exact MatchingPairFeedback.query_unique unique hp _

private theorem all_bans_respect_model {s : State} (unique : Unique s) {store : Store}
    (valid : Valid s.2 store)
    (w : Nat → Lit) (entries : ∀ d ∈ s.1, w d.2 ∈ d.1)
    (links : ∀ d ∈ s.1, ∀ e ∈ s.1, d.2 ≠ e.2 →
      allowed s.2 (offer d (w d.2)) (offer e (w e.2)) = true)
    (d : Domain) (hd : d ∈ s.1) (e : Domain) (he : e ∈ s.1) :
    (offer d (w d.2),offer e (w e.2)) ∉ banned store (requests s) := by
  intro rejects
  obtain ⟨r,found,same⟩ := List.mem_map.mp rejects
  obtain ⟨listed,hit⟩ := List.mem_filter.mp found
  obtain ⟨b,hb,p,hp,allowedPair,eq⟩ := request_origin listed
  rw [same] at allowedPair eq
  obtain ⟨first,second⟩ := MatchingPairFeedback.boundary_offer_rows allowedPair
  obtain ⟨left,right,_⟩ := MatchingPairFeedback.boundary_live hb
  have dEq : d = b.1 := eq_of_id unique hd left first
  have eEq : e = b.2 := eq_of_id unique he right second
  subst d
  subst e
  obtain ⟨ns,_,rfl⟩ := MatchingPairFeedback.piece_from_exterior hp
  let piece := MatchingComponents.piece (MatchingPairFeedback.exterior s b) ns
  have localModel := MatchingPairFeedback.restricts_to_local_pair (ns := ns) ⟨left,right⟩ entries links
  have lifted : Model (r.2,s.2) := by
    rw [eq]
    exact MatchingRelaxation.stronger_model (new := (_,piece.2))
      ⟨fun a ha => ⟨a,ha,rfl,fun _ h => h⟩,fun _ h => (List.mem_filter.mp h).1⟩ localModel
  exact recalled_sound valid hit lifted

theorem advance_rel_sublist (f : Frame) : (advance f).1.2.Sublist f.1.2 := List.filter_sublist

theorem advance_exact {f : Frame} (unique : Unique f.1) (valid : Valid f.1.2 f.2) :
    Unique (advance f).1 ∧ Valid (advance f).1.2 (advance f).2 ∧ (Model (advance f).1 ↔ Model f.1) := by
  let stored := harvest f.1.2 f.2 (catalogue (requests f.1))
  have sound : Valid f.1.2 stored :=
    harvest_valid valid (fun _ h => request_catalogue_unique unique h)
  refine ⟨unique,?_,MatchingPairFeedback.filter_bans_exact _ _ (all_bans_respect_model unique sound)⟩
  intro q found
  exact sound q found ∘ MatchingRelaxation.stronger_model
    ⟨fun d hd => ⟨d,hd,rfl,fun _ h => h⟩,(advance_rel_sublist f).subset⟩

theorem advance_decreases {f : Frame} (changed : advance f ≠ f) :
    (advance f).1.2.length < f.1.2.length := by
  apply lt_of_le_of_ne (advance_rel_sublist f).length_le
  intro eq
  have relEq := (advance_rel_sublist f).eq_of_length eq
  have stateEq : (advance f).1 = f.1 := Prod.ext rfl relEq
  have newCache : (advance f).2 ≠ f.2 := fun h => changed (Prod.ext stateEq h)
  obtain ⟨key,listed,stored⟩ := harvest_changed newCache
  obtain ⟨r,hr,matchKey⟩ := List.mem_map.mp (List.mem_dedup.mp listed)
  have hit : recalled (advance f).2 r.2 = true :=
    List.any_eq_true.mpr ⟨key,stored,by rw [matchKey,covers_self]⟩
  have ban : r.1 ∈ banned (advance f).2 (requests f.1) :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,hit⟩)
  have seen : r.1 ∈ (advance f).1.2 := by rw [relEq]; exact request_edge_live hr
  have kept : keep (banned (advance f).2 (requests f.1)) r.1 = true :=
    (List.mem_filter.mp seen).2
  simp [keep,ban] at kept

theorem sweep_exact {s : State} (unique : Unique s) :
    Unique (sweep s).1 ∧ Valid (sweep s).1.2 (sweep s).2 ∧ (Model (sweep s).1 ↔ Model s) := by
  have iter (n : Nat) (f : Frame) (well : Unique f.1) (safe : Valid f.1.2 f.2) :
      Unique (advance^[n] f).1 ∧ Valid (advance^[n] f).1.2 (advance^[n] f).2 ∧
        (Model (advance^[n] f).1 ↔ Model f.1) := by
    induction n generalizing f with
    | zero => exact ⟨well,safe,Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      obtain ⟨w,v,eq⟩ := advance_exact well safe
      obtain ⟨w',v',eq'⟩ := ih _ w v
      exact ⟨w',v',eq'.trans eq⟩
  exact iter _ (s,[]) unique (by simp [Valid])

theorem sweep_fixed (s : State) : advance (sweep s) = sweep s := by
  have fixed (n : Nat) (f : Frame) (fuel : f.1.2.length ≤ n) :
      advance (advance^[n] f) = advance^[n] f := by
    induction n generalizing f with
    | zero =>
      have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fuel)
      have none : requests f.1 = [] := List.eq_nil_iff_forall_not_mem.mpr
        (fun _ listed => by simpa [nil] using request_edge_live listed)
      exact Prod.ext (Prod.ext rfl (by simp [advance,applyBans,nil]))
        (by simp [advance,none,catalogue,harvest])
    | succ n ih =>
      by_cases same : advance f = f
      · rw [Function.iterate_fixed same,same]
      · rw [Function.iterate_succ_apply]
        have strict := advance_decreases same
        exact ih _ (by omega)
  exact fixed _ (s,[]) le_rfl

theorem advance_rows (f : Frame) : (advance f).1.1 = f.1.1 := rfl

theorem sweep_rows (s : State) : (sweep s).1.1 = s.1 := by
  have iter (n : Nat) (f : Frame) : (advance^[n] f).1.1 = f.1.1 := by
    induction n generalizing f with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',advance_rows,ih]
  exact iter _ (s,[])

theorem sweep_rel_sublist (s : State) : (sweep s).1.2.Sublist s.2 := by
  have iter (n : Nat) (f : Frame) : (advance^[n] f).1.2.Sublist f.1.2 := by
    induction n generalizing f with
    | zero => exact List.Sublist.refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (advance_rel_sublist _).trans (ih _)
  exact iter _ (s,[])

theorem advance_links {f : Frame} (unique : Unique f.1) (valid : Valid f.1.2 f.2)
    {w : Nat → Lit} (entries : ∀ d ∈ f.1.1, w d.2 ∈ d.1)
    (links : ∀ d ∈ f.1.1, ∀ e ∈ f.1.1, d.2 ≠ e.2 →
      allowed f.1.2 (offer d (w d.2)) (offer e (w e.2)) = true) :
    ∀ d ∈ (advance f).1.1, ∀ e ∈ (advance f).1.1, d.2 ≠ e.2 →
      allowed (advance f).1.2 (offer d (w d.2)) (offer e (w e.2)) = true := by
  let stored := harvest f.1.2 f.2 (catalogue (requests f.1))
  let ban := banned stored (requests f.1)
  have sound : Valid f.1.2 stored := harvest_valid valid (fun _ h => request_catalogue_unique unique h)
  intro d hd e he apart
  have forward := all_bans_respect_model unique sound w entries links d hd e he
  have backward := all_bans_respect_model unique sound w entries links e he d hd
  have prior := Bool.and_eq_true_iff.mp (links d hd e he apart)
  have keeps₁ : keep ban (offer d (w d.2),offer e (w e.2)) = true := by
    simp [ban,keep,forward,backward]
  have keeps₂ : keep ban (offer e (w e.2),offer d (w d.2)) = true := by
    simp [ban,keep,forward,backward]
  exact Bool.and_eq_true_iff.mpr
    ⟨List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.contains_iff_mem.mp prior.1,keeps₁⟩),
     List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.contains_iff_mem.mp prior.2,keeps₂⟩)⟩

theorem sweep_links {s : State} (unique : Unique s)
    {w : Nat → Lit} (entries : ∀ d ∈ s.1, w d.2 ∈ d.1)
    (links : ∀ d ∈ s.1, ∀ e ∈ s.1, d.2 ≠ e.2 →
      allowed s.2 (offer d (w d.2)) (offer e (w e.2)) = true) :
    ∀ d ∈ (sweep s).1.1, ∀ e ∈ (sweep s).1.1, d.2 ≠ e.2 →
      allowed (sweep s).1.2 (offer d (w d.2)) (offer e (w e.2)) = true := by
  have iter (n : Nat) (f : Frame) (well : Unique f.1) (safe : Valid f.1.2 f.2)
      (values : ∀ d ∈ f.1.1, w d.2 ∈ d.1)
      (pairs : ∀ d ∈ f.1.1, ∀ e ∈ f.1.1, d.2 ≠ e.2 →
        allowed f.1.2 (offer d (w d.2)) (offer e (w e.2)) = true) :
      ∀ d ∈ (advance^[n] f).1.1, ∀ e ∈ (advance^[n] f).1.1, d.2 ≠ e.2 →
        allowed (advance^[n] f).1.2 (offer d (w d.2)) (offer e (w e.2)) = true := by
    induction n generalizing f with
    | zero => exact pairs
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      obtain ⟨well',safe',_⟩ := advance_exact well safe
      exact ih _ well' safe' values (advance_links well safe values pairs)
  exact iter _ (s,[]) unique (by simp [Valid]) entries links

theorem recalled_mono {store next : Store} (sub : store ⊆ next) {q : Query}
    (hit : recalled store q = true) : recalled next q = true := by
  obtain ⟨old,seen,cover⟩ := List.any_eq_true.mp hit
  exact List.any_eq_true.mpr ⟨old,sub seen,cover⟩

theorem harvest_replays_trial {rel : Relation} (store : Store) {qs : List Query} {q : Query}
    (listed : q ∈ qs) (refuted : trial rel q = true) :
    recalled (harvest rel store qs) q = true := by
  induction qs generalizing store with
  | nil => simp at listed
  | cons a rest ih =>
    rcases List.mem_cons.mp listed with rfl | remaining
    · have next : recalled (visit rel store q) q = true := by
        by_cases hit : recalled store q = true
        · simpa only [visit_reuses hit] using hit
        · have added : visit rel store q = q :: store := by simp [visit,hit,refuted]
          rw [added]
          exact List.any_eq_true.mpr ⟨q,List.mem_cons_self ..,covers_self q⟩
      exact recalled_mono (harvest_extends rel (visit rel store q) rest) next
    · exact ih (visit rel store a) remaining

theorem sweep_drops_refuted_request {s : State} {e : Edge} {q : Query}
    (asked : (e,q) ∈ requests s) (replied : trial s.2 q = true) :
    e ∉ (sweep s).1.2 := by
  let cache := harvest s.2 [] (catalogue (requests s))
  have key : q ∈ catalogue (requests s) := List.mem_dedup.mpr (List.mem_map_of_mem asked)
  have replay : recalled cache q = true := harvest_replays_trial [] key replied
  have ban : e ∈ banned cache (requests s) :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨asked,replay⟩)
  have drops : e ∉ (advance (s,[])).1.2 := by
    intro present
    have kept : keep (banned cache (requests s)) e = true := (List.mem_filter.mp present).2
    simp [keep,ban] at kept
  have original : e ∈ s.2 := request_edge_live asked
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (List.length_pos_of_mem original))
  have iter (n : Nat) (f : Frame) : (advance^[n] f).1.2.Sublist f.1.2 := by
    induction n with
    | zero => exact List.Sublist.refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (advance_rel_sublist _).trans ih
  intro still
  change e ∈ (advance^[s.2.length] (s,[])).1.2 at still
  rw [hn,Function.iterate_succ_apply] at still
  exact drops ((iter n _).subset still)

theorem follow_exact {s : State} (unique : Unique s) {b : Bool} (hit : follow s = some b) :
    b = true ↔ ¬ Model s := by
  obtain ⟨well,_,law⟩ := sweep_exact unique
  cases h : MatchingRelaxation.follow (sweep s).1 with
  | none => exact MatchingRelaxation.follow_exact unique (by simpa [follow,h] using hit)
  | some bit =>
    have eq : bit = b := by simpa [follow,h] using hit
    exact eq ▸ (MatchingRelaxation.follow_exact well h).trans (not_congr law)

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

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingRefutationStore
