import ResidualPhaseChoiceMatchingComponents

/-! Project one independent region onto its separator row. A cache key is
the ordered list of remaining domains in the region. Its relation is the
same for every separator value and is stored once. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingMessages

open Cslib.Logic.PL
open BinaryAffine (Lit)
open MatchingComponents (Names components dropRow piece piece_mem piece_unique)

abbrev Key := Domain × Names
abbrev Query := List Domain
abbrev Answer := Lit × Option Bool
abbrev Cache := List (Query × Option Bool)
abbrev Packet := Key × List Answer

def region (s : State) (q : Key) : State := piece (dropRow s q.1) q.2

def query (s : State) (q : Key) (x : Lit) : Query :=
  (piece (MatchingPivot.pin s (q.1,x)) q.2).1

def catalogue (s : State) (q : Key) : List Query := (q.1.1.map (query s q)).dedup

def cache (s : State) (q : Key) : Cache :=
  let rel := (region s q).2
  (catalogue s q).map fun ds => (ds,MatchingPivot.attempt (ds,rel))

def read (c : Cache) (ds : Query) : Option Bool :=
  ((c.find? (fun e => e.1 == ds)).map Prod.snd).getD none

def answers (s : State) (q : Key) : List Answer :=
  let reused := cache s q
  q.1.1.map fun x => (x,read reused (query s q x))

def keys (s : State) : List Key :=
  s.1.flatMap fun d => (components (dropRow s d)).map (d,·)

def ready (s : State) (p : Packet) : Bool :=
  !(region s p.1).1.isEmpty && p.2.all (fun a => a.2.isSome)

def choose (s : State) : Option Packet :=
  ((keys s).map fun q => (q,answers s q)).find? (ready s)

def inside (q : Key) (d : Domain) : Bool := (d.2 != q.1.2) && q.2.contains d.2

def outside (s : State) (q : Key) : List Domain := s.1.filter fun d => !inside q d

def trim (p : Packet) (d : Domain) : Domain :=
  if d.2 == p.1.1.2 then (d.1.filter fun x => p.2.contains (x,some true),d.2) else d

def erase (s : State) (p : Packet) : State :=
  ((outside s p.1).map (trim p),s.2)

def advance (s : State) : State :=
  if emptyDomain s then s else (choose s).elim s (erase s)

def sweep (s : State) : State := advance^[s.1.length] s

def follow (s : State) : Option Bool :=
  let rest := sweep s
  if emptyDomain rest then some true else
    (MatchingComponents.follow rest).orElse fun _ => MatchingComponents.follow s

def run (t rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked t [] then some true else follow (start t rows)

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

theorem query_state (s : State) (q : Key) (x : Lit) :
    (query s q x,(region s q).2) = piece (MatchingPivot.pin s (q.1,x)) q.2 := by
  cases q
  rfl

theorem catalogue_bound (s : State) (q : Key) : (catalogue s q).length ≤ q.1.1.length := by
  simpa [catalogue] using (List.dedup_sublist (q.1.1.map (query s q))).length_le

theorem distinct_values_reduce_queries {s : State} {q : Key} {x y : Lit}
    (hx : x ∈ q.1.1) (hy : y ∈ q.1.1) (different : x ≠ y) (same : query s q x = query s q y) :
    (catalogue s q).length < q.1.1.length := by
  apply lt_of_le_of_ne (catalogue_bound s q)
  intro equal
  have sameList : catalogue s q = q.1.1.map (query s q) := (List.dedup_sublist _).eq_of_length
    (by simpa only [catalogue,List.length_map] using equal)
  have noDuplicates : (q.1.1.map (query s q)).Nodup := sameList ▸ List.nodup_dedup _
  exact different (List.inj_on_of_nodup_map noDuplicates hx hy same)

theorem cache_exact {s : State} {q : Key} {x : Lit} (used : x ∈ q.1.1) :
    read (cache s q) (query s q x) =
      MatchingPivot.attempt (piece (MatchingPivot.pin s (q.1,x)) q.2) := by
  let ds := query s q x
  have listed : ds ∈ catalogue s q := List.mem_dedup.mpr (List.mem_map_of_mem used)
  have indexed : (ds,MatchingPivot.attempt (ds,(region s q).2)) ∈ cache s q := List.mem_map_of_mem listed
  unfold read
  cases lookup : (cache s q).find? (fun e => e.1 == ds) with
  | none => exact ((List.find?_eq_none.mp lookup) _ indexed (by simp)).elim
  | some found =>
    have same : found.1 = ds := beq_iff_eq.mp (List.find?_some (p := fun e : Query × Option Bool => e.1 == ds) lookup)
    obtain ⟨key,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some lookup)
    change key = ds at same
    rw [same,query_state]
    rfl

theorem same_query_reuses {s : State} {q : Key} {x y : Lit} (hx : x ∈ q.1.1) (hy : y ∈ q.1.1)
    (same : query s q x = query s q y) :
    MatchingPivot.attempt (piece (MatchingPivot.pin s (q.1,x)) q.2) =
      MatchingPivot.attempt (piece (MatchingPivot.pin s (q.1,y)) q.2) := by
  rw [← cache_exact hx,← cache_exact hy,same]

theorem answers_exact (s : State) (q : Key) :
    answers s q = q.1.1.map (fun x => (x,MatchingPivot.attempt (piece (MatchingPivot.pin s (q.1,x)) q.2))) := by
  unfold answers
  apply List.map_congr_left
  intro x hx
  rw [cache_exact hx]

theorem choose_exact {s : State} {p : Packet} (hit : choose s = some p) :
    p.1.1 ∈ s.1 ∧ p.1.2 ∈ components (dropRow s p.1.1) ∧ p.2 = answers s p.1 ∧ ready s p = true := by
  have good := List.find?_some (l := (keys s).map fun q => (q,answers s q)) (p := ready s) hit
  obtain ⟨q,seen,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
  obtain ⟨d,hd,found⟩ := List.mem_flatMap.mp seen
  obtain ⟨ns,hns,rfl⟩ := List.mem_map.mp found
  exact ⟨hd,hns,rfl,good⟩

private theorem inside_exact {q : Key} {d : Domain} :
    inside q d = true ↔ d.2 ≠ q.1.2 ∧ d.2 ∈ q.2 := by
  simp [inside]

private theorem region_mem {s : State} {q : Key} {d : Domain} :
    d ∈ (region s q).1 ↔ d ∈ s.1 ∧ inside q d = true := by
  simp [region,dropRow,MatchingComponents.piece_mem,FunctionalContract.member_others,inside_exact,and_assoc]

private theorem outside_mem {s : State} {q : Key} {d : Domain} :
    d ∈ outside s q ↔ d ∈ s.1 ∧ inside q d = false := by
  simp [outside,List.mem_filter]

theorem trim_id (p : Packet) (d : Domain) : (trim p d).2 = d.2 := by
  unfold trim
  split <;> rfl

theorem trim_sublist (p : Packet) (d : Domain) : (trim p d).1.Sublist d.1 := by
  unfold trim
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

private theorem trim_mem {p : Packet} {r : Domain} {x : Lit} :
    x ∈ (trim p r).1 ↔ x ∈ r.1 ∧ (r.2 = p.1.1.2 → p.2.contains (x,some true) = true) := by
  by_cases same : r.2 = p.1.1.2 <;> simp only [trim,beq_iff_eq,same,ite_true,ite_false,List.mem_filter,true_implies,false_implies,and_true]

theorem erase_unique {s : State} (unique : Unique s) (p : Packet) : Unique (erase s p) := by
  change (((outside s p.1).map (trim p)).map Prod.snd).Nodup
  rw [List.map_map]
  simp only [Function.comp_def,trim_id]
  exact (List.filter_sublist.map Prod.snd).nodup unique

theorem erase_decreases {s : State} {p : Packet} (good : ready s p = true) :
    (erase s p).1.length < s.1.length := by
  have nonempty : (region s p.1).1 ≠ [] := by
    intro nil
    simp [ready,nil] at good
  obtain ⟨d,used⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨source,remove⟩ := region_mem.mp used
  change ((outside s p.1).map (trim p)).length < s.1.length
  rw [List.length_map]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨d,source,by simp [remove]⟩

theorem member_answer {s : State} {q : Key} {x : Lit} (used : x ∈ q.1.1) :
    (answers s q).contains (x,some true) = true ↔
      MatchingPivot.attempt (piece (MatchingPivot.pin s (q.1,x)) q.2) = some true := by
  simp only [answers_exact,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨y,_,eq⟩
    obtain ⟨rfl,hit⟩ := Prod.mk.inj eq
    exact hit
  · intro hit
    exact ⟨x,used,Prod.ext rfl hit⟩

theorem answer_ready {s : State} {q : Key} (good : ready s (q,answers s q) = true)
    {x : Lit} (used : x ∈ q.1.1) :
    ∃ b,MatchingPivot.attempt (piece (MatchingPivot.pin s (q.1,x)) q.2) = some b := by
  have all := (Bool.and_eq_true_iff.mp good).2
  rw [show (q,answers s q).2 = answers s q from rfl,answers_exact] at all
  have hit := List.all_eq_true.mp all _ (List.mem_map_of_mem used)
  exact Option.isSome_iff_exists.mp hit

private theorem pinned_mem {s : State} {q : Key} {x : Lit} {r : Domain}
    (used : r ∈ (region s q).1) :
    MatchingPivot.trim s.2 (q.1,x) r ∈ (piece (MatchingPivot.pin s (q.1,x)) q.2).1 := by
  obtain ⟨original,sits⟩ := region_mem.mp used
  obtain ⟨different,inNames⟩ := inside_exact.mp sits
  exact piece_mem.mpr ⟨List.mem_map_of_mem
    (FunctionalContract.member_others.mpr ⟨original,different⟩),inNames⟩

theorem erase_exact {s : State} (unique : Unique s) {q : Key} (portal : q.1 ∈ s.1)
    (locality : q.2 ∈ components (dropRow s q.1)) (good : ready s (q,answers s q) = true) :
    Model (erase s (q,answers s q)) ↔ Model s := by
  let p := (q,answers s q)
  let k := erase s p
  have pinLaw (x : Lit) {b : Bool} (hit : MatchingPivot.attempt (piece (MatchingPivot.pin s (q.1,x)) q.2) = some b) :
      b = true ↔ Model (piece (MatchingPivot.pin s (q.1,x)) q.2) :=
    MatchingPivot.attempt_exact (piece_unique (MatchingPivot.pin_unique unique _) _) hit
  have saved {d : Domain} (hd : d ∈ s.1) (kept : inside q d = false) : trim p d ∈ k.1 :=
    List.mem_map_of_mem (outside_mem.mpr ⟨hd,kept⟩)
  have keepPortal : inside q q.1 = false := by simp [inside]
  constructor
  · rintro ⟨w,chosen,links⟩
    have kept {d : Domain} (hd : d ∈ s.1) (retained : inside q d = false) :
        w d.2 ∈ d.1 ∧ (d.2 = q.1.2 → p.2.contains (w d.2,some true) = true) := by
      apply (trim_mem (p := p)).mp
      simpa only [trim_id] using chosen _ (saved hd retained)
    have portalValue := kept portal keepPortal
    have branchHit := (member_answer portalValue.1).mp (portalValue.2 rfl)
    obtain ⟨inner,found,paired⟩ := (pinLaw _ branchHit).mp rfl
    have innerChoice (d : Domain) (hd : d ∈ (region s q).1) :
        inner d.2 ∈ d.1 ∧ allowed s.2 (offer q.1 (w q.1.2)) (offer d (inner d.2)) = true :=
      List.mem_filter.mp (found _ (pinned_mem hd))
    have innerPair {d e : Domain} (hd : d ∈ (region s q).1) (he : e ∈ (region s q).1) (diff : d.2 ≠ e.2) :
        allowed s.2 (offer d (inner d.2)) (offer e (inner e.2)) = true := by
      have inD := (inside_exact.mp (region_mem.mp hd).2).2
      have inE := (inside_exact.mp (region_mem.mp he).2).2
      have uses := paired (MatchingPivot.trim s.2 (q.1,w q.1.2) d) (pinned_mem hd)
        (MatchingPivot.trim s.2 (q.1,w q.1.2) e) (pinned_mem he) diff
      exact (MatchingComponents.piece_allowed inD inE).symm.trans uses
    have outerPair {d e : Domain} (hd : d ∈ s.1) (he : e ∈ s.1) (hD : inside q d = false)
        (hE : inside q e = false) (diff : d.2 ≠ e.2) :
        allowed s.2 (offer d (w d.2)) (offer e (w e.2)) = true := by
      have diff' : (trim p d).2 ≠ (trim p e).2 := by simpa only [trim_id] using diff
      simpa only [trim_id,offer,erase] using links _ (saved hd hD) _ (saved he hE) diff'
    have cross {d e : Domain} (hd : d ∈ s.1) (inD : inside q d = false) (he : e ∈ (region s q).1) :
        allowed s.2 (offer d (w d.2)) (offer e (inner e.2)) = true := by
      by_cases same : d.2 = q.1.2
      · obtain rfl := eq_of_id unique hd portal same
        exact (innerChoice e he).2
      · let plan := MatchingComponents.components_layout (dropRow s q.1)
        have dropD : d ∈ (dropRow s q.1).1 := FunctionalContract.member_others.mpr ⟨hd,same⟩
        obtain ⟨outsideNames,regionD,atD⟩ := plan.cover d dropD
        obtain ⟨origE,seenE⟩ := region_mem.mp he
        obtain ⟨offE,atE⟩ := inside_exact.mp seenE
        have dropE : e ∈ (dropRow s q.1).1 := FunctionalContract.member_others.mpr ⟨origE,offE⟩
        have regionsDiffer : outsideNames ≠ q.2 := by
          intro equal
          exact Bool.false_ne_true (inD.symm.trans (inside_exact.mpr ⟨same,equal ▸ atD⟩))
        exact plan.separated regionD locality regionsDiffer dropD dropE atD atE _
          (kept hd inD).1 _ (innerChoice e he).1
    let value (i : Nat) : Lit := if inside q ([],i) then inner i else w i
    have keyAt (d : Domain) : inside q ([],d.2) = inside q d := rfl
    refine ⟨value,?_,?_⟩
    · intro d hd
      cases h : inside q d with
      | true => simpa [value,keyAt,h] using (innerChoice d (region_mem.mpr ⟨hd,h⟩)).1
      | false => simpa [value,keyAt,h] using (kept hd h).1
    · intro d hd e he diff
      cases h : inside q d <;> cases k : inside q e
      · simpa [value,keyAt,h,k] using outerPair hd he h k diff
      · simpa [value,keyAt,h,k] using cross hd h (region_mem.mpr ⟨he,k⟩)
      · rw [allowed_symm]
        simpa [value,keyAt,h,k] using cross he k (region_mem.mpr ⟨hd,h⟩)
      · simpa [value,keyAt,h,k] using innerPair (region_mem.mpr ⟨hd,h⟩) (region_mem.mpr ⟨he,k⟩) diff
  · rintro ⟨w,chosen,links⟩
    let x := w q.1.2
    have xLive : x ∈ q.1.1 := chosen _ portal
    have localModel : Model (piece (MatchingPivot.pin s (q.1,x)) q.2) := by
      refine ⟨w,?_,?_⟩
      · intro d hd
        obtain ⟨already,_⟩ := piece_mem.mp hd
        change d ∈ (others s.1 q.1).map (MatchingPivot.trim s.2 (q.1,x)) at already
        obtain ⟨r,used,rfl⟩ := List.mem_map.mp already
        obtain ⟨hr,sep⟩ := FunctionalContract.member_others.mp used
        exact List.mem_filter.mpr ⟨chosen _ hr,links _ portal _ hr sep.symm⟩
      · intro d hd e he diff
        have orig {r : Domain} (hr : r ∈ (piece (MatchingPivot.pin s (q.1,x)) q.2).1) :
            ∃ a ∈ s.1, (MatchingPivot.trim s.2 (q.1,x) a) = r := by
          have inPin := (piece_mem.mp hr).1
          change r ∈ (others s.1 q.1).map (MatchingPivot.trim s.2 (q.1,x)) at inPin
          obtain ⟨a,used,eq⟩ := List.mem_map.mp inPin
          exact ⟨a,(FunctionalContract.member_others.mp used).1,eq⟩
        have intoD := (piece_mem.mp hd).2
        have intoE := (piece_mem.mp he).2
        obtain ⟨a,ha,rfl⟩ := orig hd
        obtain ⟨b,hb,rfl⟩ := orig he
        exact (MatchingComponents.piece_allowed intoD intoE).trans (links a ha b hb diff)
    obtain ⟨bit,answer⟩ := answer_ready good xLive
    have yes := (pinLaw x answer).mpr localModel
    have stored := (member_answer xLive).mpr (yes ▸ answer)
    refine ⟨w,?_,?_⟩
    · intro r hr
      change r ∈ (outside s q).map (trim p) at hr
      obtain ⟨d,used,rfl⟩ := List.mem_map.mp hr
      rw [trim_id]
      apply (trim_mem (p := p)).mpr
      exact ⟨chosen _ (outside_mem.mp used).1,fun same => by simpa only [same] using stored⟩
    · intro r hr e he diff
      change r ∈ (outside s q).map (trim p) at hr
      change e ∈ (outside s q).map (trim p) at he
      obtain ⟨a,usedA,rfl⟩ := List.mem_map.mp hr
      obtain ⟨b,usedB,rfl⟩ := List.mem_map.mp he
      have apart : a.2 ≠ b.2 := by simpa only [trim_id] using diff
      simpa only [offer,trim_id,erase] using links a (outside_mem.mp usedA).1 b (outside_mem.mp usedB).1 apart

theorem advance_exact {s : State} (unique : Unique s) :
    Unique (advance s) ∧ (Model (advance s) ↔ Model s) := by
  unfold advance
  split
  · exact ⟨unique,Iff.rfl⟩
  · cases picked : choose s with
    | none => exact ⟨unique,Iff.rfl⟩
    | some p =>
      obtain ⟨q,a⟩ := p
      obtain ⟨portal,locality,proper,good⟩ := choose_exact picked
      change a = answers s q at proper
      subst a
      exact ⟨erase_unique unique _,erase_exact unique portal locality good⟩

theorem advance_decreases {s : State} (active : emptyDomain s ≠ true) {p : Packet}
    (hit : choose s = some p) : (advance s).1.length < s.1.length := by
  rw [advance,ite_eq_right active,hit]
  exact erase_decreases (choose_exact hit).2.2.2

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
  have stop (n : Nat) (t : State) (fuel : t.1.length ≤ n) :
      emptyDomain (advance^[n] t) = true ∨ choose (advance^[n] t) = none := by
    induction n generalizing t with
    | zero =>
      have nil : t.1 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fuel)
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
  · cases prior : MatchingComponents.follow rest with
    | none => exact MatchingComponents.follow_exact unique (by simpa [follow,rest,empty,prior] using hit)
    | some bit =>
      have eq : bit = b := by simpa [follow,rest,empty,prior] using hit
      exact eq ▸ ((MatchingComponents.follow_exact well prior).trans (not_congr law))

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

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingMessages
