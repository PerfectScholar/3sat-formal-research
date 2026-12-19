import ResidualUnatePhaseWidth

namespace CanonicalResidual.ProjectionWidth.Unate

open Cslib.Logic.PL
open TernaryTable (Sample assignment samples)

abbrev Query := Phases × Clause Nat

def units (f : CNF Nat) : Clause Nat := (f.filter (fun r => r.length == 1)).flatten

def incident (f : CNF Nat) (l : Literal Nat) : Clause Nat :=
  ((f.filter (·.contains l)).map (fun r => r.filter (· != l))).flatten

def req (q : Query) (s : Sample) : Clause Nat :=
  q.2.map flip ++ units q.1.1 ++ units q.1.2 ++
    q.2.flatMap (fun l => incident (if assignment s l.1 then q.1.2 else q.1.1) l)

def choices (ls : Clause Nat) : List Sample := samples 4 (ls.map Prod.fst).dedup

def possible (q : Query) : Bool := (choices q.2).any (fun s => consistent (req q s))

def hasHole (p : Phases) : Bool :=
  !p.1.contains [] && !p.2.contains [] &&
    p.1.any (fun r => (r.length == 2) &&
      p.2.any (fun s => (s.length == 2) && possible (p, r ++ s)))

def Good (p : Phases) : Prop :=
  consistent p.1.flatten = true ∧ consistent p.2.flatten = true ∧
    (∀ r ∈ p.1, r.length ≤ 2 ∧ r.Nodup) ∧ (∀ r ∈ p.2, r.length ≤ 2 ∧ r.Nodup)

theorem choices_count (ls : Clause Nat) : (choices ls).length ≤ 16 := TernaryTable.samples_length 4 _

private theorem unit_spec {f : CNF Nat} {l : Literal Nat} : l ∈ units f ↔ [l] ∈ f := by
  constructor
  · intro h
    obtain ⟨r, hr, hl⟩ := List.mem_flatten.mp h
    obtain ⟨inF, len⟩ := List.mem_filter.mp hr
    rcases r with _ | ⟨a, r⟩
    · simp at len
    have length := beq_iff_eq.mp len
    have empty : r = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at length; omega)
    subst r
    simpa [List.mem_singleton.mp hl] using inF
  · intro h
    exact List.mem_flatten.mpr ⟨[l], List.mem_filter.mpr ⟨h, by simp⟩, by simp⟩

private theorem incident_spec {f : CNF Nat} {l m : Literal Nat} :
    m ∈ incident f l ↔ ∃ r ∈ f, l ∈ r ∧ m ∈ r ∧ m ≠ l := by
  constructor
  · intro seen
    obtain ⟨_, through, hit⟩ := List.mem_flatten.mp seen
    obtain ⟨r, filtered, rfl⟩ := List.mem_map.mp through
    obtain ⟨hr, hl⟩ := List.mem_filter.mp filtered
    obtain ⟨hm, apart⟩ := List.mem_filter.mp hit
    exact ⟨r, hr, List.contains_iff_mem.mp hl, hm, bne_iff_ne.mp apart⟩
  · rintro ⟨r, hr, hl, hm, apart⟩
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, List.contains_iff_mem.mpr hl⟩),
      List.mem_filter.mpr ⟨hm, bne_iff_ne.mpr apart⟩⟩

private theorem row_other {r : Clause Nat} {l m : Literal Nat}
    (wide : r.length ≤ 2) (hl : l ∈ r) (hm : m ∈ r) (apart : m ≠ l) :
    ∀ z ∈ r, z = l ∨ z = m := by
  intro z hz
  by_contra! h
  have distinct : [l, m, z].Nodup := by simp [apart.symm, h.1.symm, h.2.symm]
  have cap := distinct.length_le_of_subset (show [l,m,z] ⊆ r from by
    intro x hx
    rcases (by simpa using hx : x = l ∨ x = m ∨ x = z) with rfl | rfl | rfl
    · exact hl
    · exact hm
    · exact hz)
  simp at cap
  omega

private theorem binary_other {r : Clause Nat} (size : r.length = 2) (unique : r.Nodup)
    (l : Literal Nat) : ∃ m ∈ r, m ≠ l := by
  by_contra! no
  have cap := unique.length_le_of_subset (show r ⊆ [l] from fun m hm => List.mem_singleton.mpr (no m hm))
  simp at cap
  omega

private theorem no_conflict {a : Nat → Bool} {rs : Clause Nat}
    (satisfies : ∀ l ∈ rs, l.eval a = true) : consistent rs = true := by
  apply (consistent_spec rs).mpr
  intro l used blocked
  have found := satisfies (flip l) blocked
  simp [eval_flip, satisfies l used] at found

private theorem req_scope {q : Query} {s : Sample} :
    req q s ⊆ q.2.map flip ++ (q.1.1.flatten ++ q.1.2.flatten) := by
  intro l used
  simp only [req, List.mem_append] at *
  rcases used with ((pin | u) | v) | group
  · exact Or.inl pin
  · exact Or.inr (Or.inl (List.mem_flatten.mpr ⟨[l], unit_spec.mp u, by simp⟩))
  · exact Or.inr (Or.inr (List.mem_flatten.mpr ⟨[l], unit_spec.mp v, by simp⟩))
  · obtain ⟨i, _, hl⟩ := List.mem_flatMap.mp group
    split at hl
    · obtain ⟨r, hr, _, use, _⟩ := incident_spec.mp hl
      exact Or.inr (Or.inr (List.mem_flatten.mpr ⟨r, hr, use⟩))
    · obtain ⟨r, hr, _, use, _⟩ := incident_spec.mp hl
      exact Or.inr (Or.inl (List.mem_flatten.mpr ⟨r, hr, use⟩))

private def fill (p : Phases) (requirements : Clause Nat) (v : Nat) : Bool :=
  if requirements.contains (v, true) then true
  else if requirements.contains (v, false) then false
  else p.1.flatten.contains (v, true) && p.2.flatten.contains (v, true)

private theorem fill_req {p : Phases} {ls : Clause Nat} (ok : consistent ls = true)
    {l : Literal Nat} (used : l ∈ ls) : l.eval (fill p ls) = true := by
  rcases l with ⟨v, b⟩
  cases b
  · have no := (consistent_spec ls).mp ok (v, false) used
    simp [flip] at no
    simp [Literal.eval, fill, no, used]
  · simp [Literal.eval, fill, used]

private theorem fill_shared {q : Query} {s : Sample} (h : Good q.1) {l : Literal Nat}
    (left : l ∈ q.1.1.flatten) (right : l ∈ q.1.2.flatten) (free : l ∉ q.2) :
    l.eval (fill q.1 (req q s)) = true := by
  have awayA := (consistent_spec _).mp h.1 l left
  have awayB := (consistent_spec _).mp h.2.1 l right
  have no : flip l ∉ req q s := by
    intro hit
    rcases List.mem_append.mp (req_scope hit) with pin | rest
    · obtain ⟨j, used, same⟩ := List.mem_map.mp pin
      have inj : Function.Injective flip := by intro a b eq; simpa [flip, Prod.ext_iff] using eq
      exact free (inj same ▸ used)
    · exact (List.mem_append.mp rest).elim awayA awayB
  rcases l with ⟨v, b⟩
  cases b
  · have noReq : (req q s).contains (v, true) = false :=
      Bool.eq_false_iff.mpr (fun h => no (List.contains_iff_mem.mp h))
    have noLeft : q.1.1.flatten.contains (v, true) = false :=
      Bool.eq_false_iff.mpr (fun h => awayA (List.contains_iff_mem.mp h))
    simp only [Literal.eval, fill, noReq, noLeft, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    split <;> rfl
  · simp [flip] at no
    simp [Literal.eval, fill, no, left, right]

private theorem requirements_cover {p : Phases} (shape : Good p) (nonemptyA : [] ∉ p.1)
    (nonemptyB : [] ∉ p.2) {pins : Clause Nat} {s : Sample} (ok : consistent (req (p,pins) s) = true) :
    ProjectionWidth.Covered 3 (names p) (model p) (fill p (req (p,pins) s)) := by
  let a := fill p (req (p,pins) s)
  apply (covered_iff shape.1 shape.2.1 a).mpr
  intro r hr t ht badR badT
  have unitsSatisfied {l : Literal Nat} (member : [l] ∈ p.1 ∨ [l] ∈ p.2) : l.eval a = true := by
    apply fill_req ok
    rcases member with mem | mem
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (unit_spec.mpr mem)))
    · exact List.mem_append_left _ (List.mem_append_right _ (unit_spec.mpr mem))
  have binary {f : CNF Nat} {c : Clause Nat} (cap : c.length ≤ 2) (hc : c ∈ f) (noNil : [] ∉ f)
      (small : ∀ l, [l] ∈ f → l.eval a = true) (bad : c.eval a = false) : c.length = 2 := by
    rcases c with _ | ⟨l, c⟩
    · exact (noNil hc).elim
    rcases c with _ | ⟨m, c⟩
    · have good := small l hc
      simp [Clause.eval_cons, good] at bad
    · simp only [List.length_cons] at *
      omega
  have rn := shape.2.2.1 r hr
  have tn := shape.2.2.2 t ht
  have rb := binary rn.1 hr nonemptyA (fun _ h => unitsSatisfied (Or.inl h)) badR
  have tb := binary tn.1 ht nonemptyB (fun _ h => unitsSatisfied (Or.inr h)) badT
  apply (long_iff rn.1 tn.1 rn.2 tn.2).mpr
  refine ⟨rb, tb, fun l hl hlt => ?_⟩
  have miss := clause_failed.mp badR l hl
  by_cases pin : l ∈ pins
  · have group {x : Literal Nat} (seen : x ∈ incident (if assignment s l.1 then p.2 else p.1) l) :
        x.eval a = true := fill_req ok (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, pin, seen⟩))
    cases side : assignment s l.1
    · obtain ⟨x, hx, apart⟩ := binary_other rb rn.2 l
      have good := group (by simp only [side, Bool.false_eq_true, ↓reduceIte]; exact incident_spec.mpr ⟨r,hr,hl,hx,apart⟩)
      rw [clause_failed.mp badR x hx] at good
      contradiction
    · obtain ⟨x, hx, apart⟩ := binary_other tb tn.2 l
      have good := group (by simp only [side, ↓reduceIte]; exact incident_spec.mpr ⟨t,ht,hlt,hx,apart⟩)
      rw [clause_failed.mp badT x hx] at good
      contradiction
  · have good := fill_shared (q := (p,pins)) (s := s) shape
      (List.mem_flatten.mpr ⟨r,hr,hl⟩) (List.mem_flatten.mpr ⟨t,ht,hlt⟩) pin
    exact Bool.false_ne_true (miss.symm.trans good)

theorem hasHole_spec {p : Phases} (shape : Good p) :
    hasHole p = true ↔ ¬ WidthThree p := by
  classical
  constructor
  · intro hit represented
    obtain ⟨noBoth, found⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp noBoth
    obtain ⟨r, inA, passed⟩ := List.any_eq_true.mp found
    obtain ⟨_, rest⟩ := Bool.and_eq_true_iff.mp passed
    obtain ⟨t, inB, last⟩ := List.any_eq_true.mp rest
    obtain ⟨_, opt⟩ := Bool.and_eq_true_iff.mp last
    obtain ⟨s, _, ok⟩ := List.any_eq_true.mp opt
    have noA : [] ∉ p.1 := by simpa using left
    have noB : [] ∉ p.2 := by simpa using right
    let a := fill p (req (p,r++t) s)
    have bad {l : Literal Nat} (pinned : l ∈ r ++ t) : l.eval a = false := by
      have sign := fill_req (p := p) ok (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map_of_mem (f := flip) pinned))))
      simpa [eval_flip] using sign
    have badA : r.eval a = false := clause_failed.mpr (fun l hl => bad (List.mem_append_left _ hl))
    have badB : t.eval a = false := clause_failed.mpr (fun l hl => bad (List.mem_append_right _ hl))
    have projected := (ProjectionWidth.representable_iff ..).mp represented a (requirements_cover shape noA noB ok)
    rcases projected with found | found
    · have good := (CNF.eval_eq_true_iff ..).mp found r inA
      simp [badA] at good
    · have good := (CNF.eval_eq_true_iff ..).mp found t inB
      simp [badB] at good
  · intro missing
    have hole : ∃ a, ProjectionWidth.Covered 3 (names p) (model p) a ∧ ¬ model p a := by
      by_contra! exactAll
      exact missing ((ProjectionWidth.representable_iff ..).mpr exactAll)
    obtain ⟨a, covered, fail⟩ := hole
    have failA : p.1.eval a ≠ true := fun h => fail (Or.inl h)
    have failB : p.2.eval a ≠ true := fun h => fail (Or.inr h)
    have badRow (f : CNF Nat) (h : f.eval a ≠ true) : ∃ r ∈ f, r.eval a = false := by
      by_contra! all
      exact h ((CNF.eval_eq_true_iff ..).mpr fun r hr => Bool.eq_true_of_not_eq_false (all r hr))
    obtain ⟨r, inA, badR⟩ := badRow p.1 failA
    obtain ⟨t, inB, badT⟩ := badRow p.2 failB
    have long := (covered_iff shape.1 shape.2.1 a).mp covered
    have sizes {u v : Clause Nat} (hu : u ∈ p.1) (hv : v ∈ p.2) (bu : u.eval a = false) (bv : v.eval a = false) :=
      (long_iff (shape.2.2.1 u hu).1 (shape.2.2.2 v hv).1 (shape.2.2.1 u hu).2 (shape.2.2.2 v hv).2).mp
        (long u hu v hv bu bv)
    have noA : [] ∉ p.1 := fun seen => by have cap := (sizes seen inB rfl badT).1; simp at cap
    have noB : [] ∉ p.2 := fun seen => by have cap := (sizes inA seen badR rfl).2.1; simp at cap
    obtain ⟨rr, tt, _⟩ := sizes inA inB badR badT
    let pins := r ++ t
    have cap : (pins.map Prod.fst).dedup.length ≤ 4 := by
      refine (List.dedup_sublist _).length_le.trans ?_
      simp [pins, rr, tt]
    let phase (v : Nat) := decide (∃ c ∈ p.1, (v, !a v) ∈ c ∧ c.eval a = false)
    obtain ⟨s, used, sides⟩ := TernaryTable.samples_complete cap (List.nodup_dedup _) phase
    have pinBad {l : Literal Nat} (pinned : l ∈ pins) : l.eval a = false :=
      (List.mem_append.mp pinned).elim (clause_failed.mp badR l) (clause_failed.mp badT l)
    have coveredChoice {l : Literal Nat} (pinned : l ∈ pins) :
        ∀ c ∈ (if assignment s l.1 then p.2 else p.1), l ∈ c → c.eval a = true := by
      have selected := sides l.1 (List.mem_dedup.mpr (List.mem_map_of_mem pinned))
      have sign : (l.1,!a l.1) = l := Prod.ext rfl (false_sign (pinBad pinned)).symm
      rw [selected]
      by_cases leftRejects : ∃ c ∈ p.1, (l.1,!a l.1) ∈ c ∧ c.eval a = false
      · simp only [phase, leftRejects, decide_true, ↓reduceIte]
        obtain ⟨u, hu, hlu, bu⟩ := leftRejects
        intro c hc hlc
        apply Bool.eq_true_of_not_eq_false
        intro bc
        exact (sizes hu hc bu bc).2.2 l (sign ▸ hlu) hlc
      · simp only [phase, leftRejects, decide_false, Bool.false_eq_true, ↓reduceIte]
        intro c hc hlc
        exact Bool.eq_true_of_not_eq_false (fun bad => leftRejects ⟨c,hc,sign.symm ▸ hlc,bad⟩)
    have allReq : ∀ l ∈ req (p,pins) s, l.eval a = true := by
      intro l hl
      simp only [req, List.mem_append] at hl
      rcases hl with ((pin | u) | v) | group
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp pin
        simp [eval_flip, pinBad hj]
      · apply Bool.eq_true_of_not_eq_false
        intro no
        have single : Clause.eval a [l] = false := by simp [Clause.eval_cons, no]
        have impossible := (sizes (unit_spec.mp u) inB single badT).1
        simp at impossible
      · apply Bool.eq_true_of_not_eq_false
        intro no
        have single : Clause.eval a [l] = false := by simp [Clause.eval_cons, no]
        have impossible := (sizes inA (unit_spec.mp v) badR single).2.1
        simp at impossible
      · obtain ⟨j, hj, hit⟩ := List.mem_flatMap.mp group
        obtain ⟨c, hc, hjc, hlc, diff⟩ := incident_spec.mp hit
        have cap : c.length ≤ 2 := by
          split at hc
          · exact (shape.2.2.2 c hc).1
          · exact (shape.2.2.1 c hc).1
        obtain ⟨k, hk, good⟩ := (Clause.eval_eq_true_iff ..).mp (coveredChoice hj c hc hjc)
        have truth : k.eval a = true := by simpa [Literal.eval] using good
        rcases row_other cap hjc hlc diff k hk with same | same
        · rw [same, pinBad hj] at truth
          contradiction
        · simpa only [same] using truth
    apply Bool.and_eq_true_iff.mpr
    refine ⟨Bool.and_eq_true_iff.mpr ⟨by simpa using noA, by simpa using noB⟩, ?_⟩
    exact List.any_eq_true.mpr ⟨r, inA, Bool.and_eq_true_iff.mpr
      ⟨beq_iff_eq.mpr rr, List.any_eq_true.mpr ⟨t, inB, Bool.and_eq_true_iff.mpr
        ⟨beq_iff_eq.mpr tt, List.any_eq_true.mpr ⟨s, used, no_conflict allReq⟩⟩⟩⟩⟩

end CanonicalResidual.ProjectionWidth.Unate

#print axioms CanonicalResidual.ProjectionWidth.Unate.hasHole_spec
