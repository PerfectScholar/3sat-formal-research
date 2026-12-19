import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionMatching
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionCoverSolver

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.MatchingCover

open Merge (Edges)

theorem matching_subset {cs ds : Clauses} (shape : Matching cs) (sub : ds ⊆ cs) : Matching ds :=
  ⟨fun c hc => shape.1 c (sub hc),fun c hc d hd => shape.2 c (sub hc) d (sub hd)⟩

theorem without_clause {cs : Clauses} {c : Clause} (shape : Matching cs) (hc : c ∈ cs) {e : Link}
    (endpt : Touches e c) : without e cs = cs.filter (· != c) := by
  apply List.filter_congr
  intro d hd
  have same : Touches e d ↔ d = c := by
    constructor
    · exact fun here => shape.2 d hd c hc e here endpt
    · rintro rfl
      exact endpt
  have skip : (e ≠ d.1 ∧ e ≠ d.2) ↔ d ≠ c := by
    simpa [Touches,not_or] using not_congr same
  apply Bool.eq_iff_iff.mpr
  simpa only [Bool.and_eq_true,bne_iff_ne,ne_comm] using skip

private theorem removed_count {cs : Clauses} {c : Clause} (hc : c ∈ cs) :
    (cs.filter (· != c)).dedup.length + 1 = cs.dedup.length := by
  let rest := c :: (cs.filter (· != c)).dedup
  have distinct : rest.Nodup := List.nodup_cons.mpr ⟨by simp,List.nodup_dedup _⟩
  have mem (d : Clause) : d ∈ rest ↔ d ∈ cs.dedup := by
    simp only [rest,List.mem_cons,List.mem_dedup,List.mem_filter,bne_iff_ne]
    by_cases same : d = c
    · simp [same,hc]
    · simp [same]
  have sameSize := Nat.le_antisymm
    (distinct.length_le_of_subset (fun d hd => (mem d).mp hd))
    ((List.nodup_dedup cs).length_le_of_subset (fun d hd => (mem d).mpr hd))
  exact sameSize

theorem coverCalls_of_short {cap : Nat} {cs : Clauses} (shape : Matching cs)
    (short : cap < cs.dedup.length) : coverCalls cap cs + 1 = 2^(cap+1) := by
  induction cap generalizing cs with
  | zero => rfl
  | succ cap ih =>
    cases cs with
    | nil => simp at short
    | cons c cs =>
      have left := without_clause shape (c := c) List.mem_cons_self (.inl rfl)
      have right := without_clause shape (c := c) List.mem_cons_self (.inr rfl)
      let next := (c::cs).filter (· != c)
      have step := removed_count (cs := c::cs) List.mem_cons_self
      have enough : cap < next.dedup.length := by change next.dedup.length + 1 = _ at step; omega
      have sub : next ⊆ c::cs := fun _ used => (List.mem_filter.mp used).1
      have calls := ih (matching_subset shape sub) enough
      simp only [coverCalls,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons,left,right]
      change 1 + coverCalls cap next + coverCalls cap next + 1 = 2^(cap+1+1)
      rw [Nat.pow_succ]
      omega

def FirstCover (cs : Clauses) (xs : Edges) : Prop :=
  xs.Nodup ∧ ∀ e, e ∈ xs ↔ ∃ c ∈ cs, c.1 = e

theorem findCover_first {cap : Nat} {cs : Clauses} {xs : Edges}
    (shape : Matching cs) (found : findCover cap cs = some xs) : FirstCover cs xs := by
  have emptyList {k : Nat} {es : Edges} (h : findCover k [] = some es) : FirstCover [] es := by
    have empty : es = [] := by cases k <;> simpa [findCover] using h.symm
    simp [FirstCover,empty]
  induction cap generalizing cs xs with
  | zero =>
    cases cs with
    | nil => exact emptyList found
    | cons c cs => simp [findCover] at found
  | succ cap ih =>
    cases cs with
    | nil => exact emptyList found
    | cons c cs =>
      have left := without_clause shape (c := c) List.mem_cons_self (.inl rfl)
      have right := without_clause shape (c := c) List.mem_cons_self (.inr rfl)
      let next := (c::cs).filter (· != c)
      have sub : next ⊆ c::cs := fun _ used => (List.mem_filter.mp used).1
      cases step : findCover cap next with
      | none =>
        change findCover cap ((c::cs).filter (· != c)) = none at step
        simp only [findCover,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons,left,right] at found
        rw [step] at found
        change (none : Option Edges) = some xs at found
        contradiction
      | some es =>
        have old := ih (matching_subset shape sub) step
        change findCover cap ((c::cs).filter (· != c)) = some es at step
        simp only [findCover,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons,left,right] at found
        rw [step] at found
        have output : c.1 :: es = xs := Option.some.inj found
        subst xs
        constructor
        · apply List.nodup_cons.mpr
          refine ⟨fun bad => ?_,old.1⟩
          obtain ⟨d,hd,same⟩ := (old.2 _).mp bad
          have cd := shape.2 d (sub hd) c List.mem_cons_self c.1 (.inl same.symm) (.inl rfl)
          exact (bne_iff_ne.mp (List.mem_filter.mp hd).2) cd
        · intro e
          rw [List.mem_cons,old.2]
          constructor
          · rintro (rfl | ⟨d,hd,rfl⟩)
            · exact ⟨c,List.mem_cons_self,rfl⟩
            · exact ⟨d,sub hd,rfl⟩
          · rintro ⟨d,hd,rfl⟩
            by_cases same : d = c
            · exact .inl (congrArg Prod.fst same)
            · exact .inr ⟨d,List.mem_filter.mpr ⟨hd,bne_iff_ne.mpr same⟩,rfl⟩

def quickCover (cap : Nat) (cs : Clauses) : Option Edges :=
  let distinct := cs.dedup
  if distinct.length ≤ cap then some (distinct.map Prod.fst) else none

theorem quickCover_exact {cap : Nat} {cs : Clauses} (shape : Matching cs) :
    (∃ xs,quickCover cap cs = some xs) ↔ (∃ xs,findCover cap cs = some xs) := by
  simpa [quickCover] using (matching_cover_threshold shape cap).symm

theorem quickCover_first {cap : Nat} {cs : Clauses} {xs : Edges}
    (shape : Matching cs) (h : quickCover cap cs = some xs) : FirstCover cs xs := by
  by_cases room : cs.dedup.length ≤ cap
  · have eq : cs.dedup.map Prod.fst = xs := by simpa [quickCover,room] using h
    subst xs
    constructor
    · apply (List.nodup_dedup cs).map_on
      intro c hc d hd eq
      exact shape.2 c (List.mem_dedup.mp hc) d (List.mem_dedup.mp hd) c.1 (.inl rfl) (.inl eq)
    · intro e
      simp [List.mem_map]
  · simp [quickCover,room] at h

private theorem active_subset (cover : Edges) (word : List Bool) : active cover word ⊆ cover := by
  intro e used
  obtain ⟨p,listed,rfl⟩ := List.mem_map.mp used
  exact (List.of_mem_zip (List.mem_filter.mp listed).1).1

private theorem active_head (e : Link) (cover : Edges) (b : Bool) (word : List Bool) :
    active (e::cover) (b::word) = if b then e :: active cover word else active cover word := by
  cases b <;> simp [active]

theorem active_injective {cover : Edges} (distinct : cover.Nodup) {u v : List Bool}
    (lu : u.length = cover.length) (lv : v.length = cover.length)
    (same : ∀ e, e ∈ active cover u ↔ e ∈ active cover v) : u = v := by
  induction cover generalizing u v with
  | nil =>
    have eu : u = [] := List.length_eq_zero_iff.mp lu
    have ev : v = [] := List.length_eq_zero_iff.mp lv
    exact eu.trans ev.symm
  | cons e cover ih =>
    cases u with
    | nil => simp at lu
    | cons a u =>
      cases v with
      | nil => simp at lv
      | cons b v =>
        obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
        have offU : e ∉ active cover u := fun occ => fresh (active_subset cover u occ)
        have offV : e ∉ active cover v := fun occ => fresh (active_subset cover v occ)
        have head : a = b := by
          have eq := same e
          cases a <;> cases b <;> simp [active_head,offU,offV] at eq ⊢
        subst b
        congr 1
        apply ih nd (by simpa using lu) (by simpa using lv)
        intro k
        by_cases eq : k = e
        · subst k
          simp [offU,offV]
        · cases a <;> simpa [active_head,eq] using same k

theorem emitted_recovers_active {d : Data} {cover : Edges} (shape : Matching d.2.2)
    (first : FirstCover d.2.2 cover) (clean : ∀ c ∈ d.2.2, c.1 ∉ d.2.1)
    (word : List Bool) {e : Link} (tracked : e ∈ cover) :
    e ∈ emitted d cover word ↔ e ∈ active cover word := by
  obtain ⟨c,hc,rfl⟩ := (first.2 e).mp tracked
  let chosen := active cover word
  have off {r : Clause} (hr : r ∈ d.2.2) : r.2 ∉ cover := by
    intro seen
    obtain ⟨s,hs,eq⟩ := (first.2 r.2).mp seen
    have rs := shape.2 r hr s hs r.2 (.inr rfl) (.inl eq.symm)
    subst s
    exact shape.1 r hr eq
  have pickSeen {r : Clause} (hr : r ∈ d.2.2)
      (chosenHere : pick cover chosen r = c.1) : c.1 ∈ chosen := by
    have touch : Touches c.1 r := (pick_valid cover chosen r).imp (chosenHere.symm.trans) (chosenHere.symm.trans)
    have same := shape.2 r hr c hc c.1 touch (.inl rfl)
    subst r
    have rightOff : c.2 ∉ chosen := fun used => off hc (active_subset cover word used)
    by_cases yes : c.1 ∈ chosen
    · exact yes
    · have impossible : c.2 = c.1 := by simpa [pick,yes,rightOff,tracked] using chosenHere
      exact (shape.1 c hc impossible.symm).elim
  rw [emitted,List.mem_append,List.mem_append]
  constructor
  · rintro (mandatory | selected | row)
    · exact (clean c hc mandatory).elim
    · exact selected
    · obtain ⟨r,hr,eq⟩ := List.mem_map.mp row
      exact pickSeen hr eq
  · exact fun yes => .inr (.inl yes)

theorem emitted_separates_words {d : Data} {cover : Edges} {u v : List Bool}
    (shape : Matching d.2.2) (first : FirstCover d.2.2 cover)
    (clean : ∀ c ∈ d.2.2, c.1 ∉ d.2.1)
    (lu : u.length = cover.length) (lv : v.length = cover.length)
    (same : ∀ e, e ∈ emitted d cover u ↔ e ∈ emitted d cover v) : u = v := by
  apply active_injective first.1 lu lv
  intro e
  by_cases used : e ∈ cover
  · rw [← emitted_recovers_active shape first clean u used,← emitted_recovers_active shape first clean v used]
    exact same e
  · exact iff_of_false (fun h => used (active_subset cover u h)) (fun h => used (active_subset cover v h))

theorem actual_masks_distinct {q : Query} {cap : Nat} {cover : Edges} {u v : List Bool}
    (shape : Matching (prepare q).2) (coverMade : findCover cap (prepare q).2 = some cover)
    (usedU : u ∈ masks cap cover) (usedV : v ∈ masks cap cover)
    (same : ∀ e, e ∈ emitted (snapshot q) cover u ↔ e ∈ emitted (snapshot q) cover v) : u = v := by
  have small := (findCover_sound coverMade).2
  rw [masks_are_words small,words_exact] at usedU usedV
  apply emitted_separates_words shape (findCover_first shape coverMade) _ usedU usedV same
  intro c hc
  have remains := (List.mem_filter.mp hc).2
  intro forced
  change c.1 ∈ mandatory (obligations q) at forced
  simp [forced] at remains

private def triangle : Query := ([(2,3,4),(2,4,5),(2,3,5)],0,1)
private def triangleCover : Edges := [(2,3),(2,4)]

theorem shared_triangle_collision :
    findCover 2 (prepare triangle).2 = some triangleCover ∧
    (∀ e, e ∈ emitted (snapshot triangle) triangleCover [false,false] ↔
      e ∈ emitted (snapshot triangle) triangleCover [false,true]) := by
  refine ⟨rfl,?_⟩
  intro e
  change e ∈ [(2,4),(2,5),(2,5)] ↔ e ∈ [(2,4),(2,4),(2,4),(2,5)]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  tauto

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.MatchingCover
