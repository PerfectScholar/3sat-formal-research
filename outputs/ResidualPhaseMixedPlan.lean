import ResidualPhaseBinaryAllocation

namespace CanonicalResidual.ProjectionWidth.Mixed

open Cslib.Logic.PL
open Unate (Phases eval_flip clause_failed incident)
open TernaryTable (Sample assignment)
open Allocation (requires)

abbrev Query := Phases × Clause Nat

def shared (p : Phases) : Clause Nat := (p.1.flatten.filter p.2.flatten.contains).dedup

def impure (p : Phases) : List Nat :=
  (((shared p).filter (fun l => (p.1.flatten ++ p.2.flatten).contains (Unate.flip l))).map Prod.fst).dedup

def favored (q : Query) : Clause Nat :=
  (shared q.1).filter (fun l => !(impure q.1).contains l.1 && !q.2.contains l)

def fixed (p : Phases) (s : Sample) : Clause Nat := (impure p).map (fun v => (v, assignment s v))

def base (q : Query) (s : Sample) : Clause Nat :=
  q.2.map Unate.flip ++ Unate.units q.1.1 ++ Unate.units q.1.2 ++ fixed q.1 s ++ favored q

def index (l : Literal Nat) : Nat := 2*l.1 + l.2.toNat

def decode (n : Nat) : Literal Nat := (n / 2, n % 2 == 1)

theorem decode_index (l : Literal Nat) : decode (index l) = l := by
  obtain ⟨v,b⟩ := l
  cases b
  · have div : (2*v+0)/2 = v := by omega
    have mod : (2*v+0)%2 = 0 := by omega
    change ((2*v+0)/2, (2*v+0)%2 == 1) = (v,false)
    rw [div, mod]
    rfl
  · have div : (2*v+1)/2 = v := by omega
    have mod : (2*v+1)%2 = 1 := by omega
    change ((2*v+1)/2, (2*v+1)%2 == 1) = (v,true)
    rw [div, mod]
    rfl

def block (p : Phases) (l : Literal Nat) : Allocation.Group :=
  (index l, (incident p.1 l, incident p.2 l))

def plan (q : Query) (s : Sample) : Allocation.Plan :=
  let required := base q s
  (required, ((shared q.1).filter (fun l => required.contains (Unate.flip l))).map (block q.1))

def Normal (p : Phases) : Prop := ∀ b : Bool, ∀ r ∈ (if b then p.2 else p.1), r.length ≤ 2 ∧ r.Nodup

def Separated (p : Phases) (a : Nat → Bool) : Prop :=
  ∀ r ∈ p.1, ∀ s ∈ p.2, r.eval a = false → s.eval a = false → 3 < (r ++ s).dedup.length

theorem mem_shared {p : Phases} {l : Literal Nat} : l ∈ shared p ↔ l ∈ p.1.flatten ∧ l ∈ p.2.flatten := by
  simp only [shared, List.mem_dedup, List.mem_filter, List.contains_iff_mem]

theorem mem_impure {p : Phases} {v : Nat} : v ∈ impure p ↔
    ∃ l ∈ shared p, l.1 = v ∧ Unate.flip l ∈ p.1.flatten ++ p.2.flatten := by
  simp only [impure, List.mem_dedup, List.mem_map, List.mem_filter, List.contains_iff_mem]
  tauto

private theorem mem_favored {q : Query} {l : Literal Nat} :
    l ∈ favored q ↔ l ∈ shared q.1 ∧ l.1 ∉ impure q.1 ∧ l ∉ q.2 := by
  simp only [favored, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  exact and_congr_right (fun _ => and_congr (not_congr List.contains_iff_mem) (not_congr List.contains_iff_mem))

private theorem mem_units {f : CNF Nat} {l : Literal Nat} : l ∈ Unate.units f ↔ [l] ∈ f := by
  constructor
  · intro has
    obtain ⟨r, hr, hit⟩ := List.mem_flatten.mp has
    obtain ⟨seen, len⟩ := List.mem_filter.mp hr
    rcases r with _ | ⟨v, tail⟩
    · simp at len
    have size := beq_iff_eq.mp len
    have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at size; omega)
    subst tail
    simpa [List.mem_singleton.mp hit] using seen
  · intro has
    exact List.mem_flatten.mpr ⟨[l], List.mem_filter.mpr ⟨has, by simp⟩, by simp⟩

private theorem mem_incident {f : CNF Nat} {l m : Literal Nat} :
    m ∈ incident f l ↔ ∃ r ∈ f, l ∈ r ∧ m ∈ r ∧ m ≠ l := by
  constructor
  · intro has
    obtain ⟨_, source, hit⟩ := List.mem_flatten.mp has
    obtain ⟨r, passed, rfl⟩ := List.mem_map.mp source
    obtain ⟨seen, member⟩ := List.mem_filter.mp passed
    obtain ⟨occurs, different⟩ := List.mem_filter.mp hit
    exact ⟨r, seen, List.contains_iff_mem.mp member, occurs, bne_iff_ne.mp different⟩
  · rintro ⟨r, hr, hl, hm, apart⟩
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, List.contains_iff_mem.mpr hl⟩),
      List.mem_filter.mpr ⟨hm, bne_iff_ne.mpr apart⟩⟩

private theorem favored_no_opposite {q : Query} {l : Literal Nat} (used : l ∈ favored q) :
    Unate.flip l ∉ q.1.1.flatten ++ q.1.2.flatten := by
  intro off
  obtain ⟨sharedHere, outside, _⟩ := mem_favored.mp used
  exact outside (mem_impure.mpr ⟨l, sharedHere, rfl, off⟩)

private theorem flip_flip (l : Literal Nat) : Unate.flip (Unate.flip l) = l := by
  obtain ⟨v,b⟩ := l
  cases b <;> rfl

private def setFavored (ls : Clause Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if ls.contains (v,true) then true else if ls.contains (v,false) then false else a v

private theorem set_true {ls : Clause Nat} {a : Nat → Bool} {l : Literal Nat} (no : Unate.flip l ∉ ls)
    (inside : l.eval a = true ∨ l ∈ ls) : l.eval (setFavored ls a) = true := by
  obtain ⟨v,b⟩ := l
  cases b
  · have safe : ls.contains (v,true) = false := Bool.eq_false_iff.mpr
      (fun h => no (List.contains_iff_mem.mp h))
    cases has : ls.contains (v,false)
    · have old := inside.resolve_right (fun h => Bool.false_ne_true (has.symm.trans (List.contains_iff_mem.mpr h)))
      simpa only [setFavored, Literal.eval, safe, has, Bool.false_eq_true, ↓reduceIte] using old
    · simp only [setFavored, Literal.eval, safe, has, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  · cases has : ls.contains (v,true)
    · have safe : ls.contains (v,false) = false := Bool.eq_false_iff.mpr
        (fun h => no (List.contains_iff_mem.mp h))
      have old := inside.resolve_right (fun h => Bool.false_ne_true (has.symm.trans (List.contains_iff_mem.mpr h)))
      simpa only [setFavored, Literal.eval, safe, has, Bool.false_eq_true, ↓reduceIte] using old
    · simp only [setFavored, Literal.eval, has, ↓reduceIte, beq_self_eq_true]

private theorem base_spec {q : Query} {s : Sample} {l : Literal Nat} :
    l ∈ base q s ↔ ((((l ∈ q.2.map Unate.flip ∨ [l] ∈ q.1.1) ∨ [l] ∈ q.1.2) ∨ l ∈ fixed q.1 s) ∨ l ∈ favored q) := by
  simp only [base, List.mem_append, mem_units]

private theorem block_spec {q : Query} {s : Sample} {g : Allocation.Group} :
    g ∈ (plan q s).2 ↔ ∃ l ∈ shared q.1, Unate.flip l ∈ base q s ∧ block q.1 l = g := by
  simp only [plan, List.mem_map, List.mem_filter, List.contains_iff_mem, and_assoc]

private theorem binary_gate {f : CNF Nat} {r : Clause Nat} {a : Nat → Bool} (cap : r.length ≤ 2)
    (seen : r ∈ f) (noEmpty : [] ∉ f) (unit : ∀ l, [l] ∈ f → l.eval a = true) (bad : r.eval a = false) :
    r.length = 2 := by
  rcases r with _ | ⟨l, _ | ⟨m, tail⟩⟩
  · exact (noEmpty seen).elim
  · have good := unit l seen
    simp [Clause.eval_cons, good] at bad
  · simp only [List.length_cons] at *
    omega

private theorem other_member {r : Clause Nat} (size : r.length = 2) (unique : r.Nodup)
    (l : Literal Nat) : ∃ m ∈ r, m ≠ l := by
  by_contra! no
  have cap := unique.length_le_of_subset (show r ⊆ [l] from fun m hm => List.mem_singleton.mpr (no m hm))
  simp at cap
  omega

private theorem neighbor_truth {r : Clause Nat} {a : Nat → Bool} {l m : Literal Nat}
    (cap : r.length ≤ 2) (hl : l ∈ r) (hm : m ∈ r) (different : m ≠ l)
    (dead : l.eval a = false) (good : r.eval a = true) : m.eval a = true := by
  obtain ⟨c, hc, sign⟩ := (Clause.eval_eq_true_iff ..).mp good
  have yes : c.eval a = true := by simpa [Literal.eval] using sign
  by_contra! no
  have cl : l ≠ c := fun e => Bool.false_ne_true (dead.symm.trans (e.symm ▸ yes))
  have cm : m ≠ c := fun e => no (e.symm ▸ yes)
  have unique : [l,m,c].Nodup := by simp [different.symm, cl, cm]
  have tooMany := unique.length_le_of_subset (show [l,m,c] ⊆ r from by
    intro x hx
    rcases (by simpa using hx : x = l ∨ x = m ∨ x = c) with rfl | rfl | rfl
    · exact hl
    · exact hm
    · exact hc)
  simp at tooMany
  omega

theorem plan_sound {q : Query} {s : Sample} (shape : Normal q.1)
    (noA : [] ∉ q.1.1) (noB : [] ∉ q.1.2) (yes : Allocation.check (plan q s) = true) :
    ∃ a, (∀ l ∈ q.2, l.eval a = false) ∧ Separated q.1 a := by
  obtain ⟨a, choose, ac, groups⟩ := (Allocation.check_spec _).mp yes
  change requires (base q s) a at ac
  have pins (l : Literal Nat) (used : l ∈ q.2) : l.eval a = false := by
    have good := ac (Unate.flip l) (base_spec.mpr (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem used))))))
    simpa [eval_flip] using good
  refine ⟨a, pins, ?_⟩
  intro r hr t ht badR badT
  have rb := binary_gate (shape false r hr).1 hr noA (fun l used =>
    ac l (base_spec.mpr (Or.inl (Or.inl (Or.inl (Or.inr used)))))) badR
  have tb := binary_gate (shape true t ht).1 ht noB (fun l used =>
    ac l (base_spec.mpr (Or.inl (Or.inl (Or.inr used))))) badT
  apply (Unate.long_iff (shape false r hr).1 (shape true t ht).1 (shape false r hr).2 (shape true t ht).2).mpr
  refine ⟨rb, tb, fun l hl hlt => ?_⟩
  have dead := clause_failed.mp badR l hl
  have common := mem_shared.mpr ⟨List.mem_flatten.mpr ⟨r,hr,hl⟩, List.mem_flatten.mpr ⟨t,ht,hlt⟩⟩
  have active : Unate.flip l ∈ base q s := by
    by_cases used : l ∈ q.2
    · exact base_spec.mpr (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem used)))))
    by_cases mixed : l.1 ∈ impure q.1
    · have assigned := ac (l.1, assignment s l.1)
        (base_spec.mpr (Or.inl (Or.inr (List.mem_map_of_mem mixed))))
      have sign : (l.1, assignment s l.1) = Unate.flip l := by
        have same : a l.1 = assignment s l.1 := by simpa [Literal.eval] using assigned
        apply Prod.ext
        · rfl
        change assignment s l.1 = !l.2
        rw [←same, Unate.false_sign dead, Bool.not_not]
      exact base_spec.mpr (Or.inl (Or.inr (sign ▸ List.mem_map_of_mem mixed)))
    · have live := ac l (base_spec.mpr (Or.inr (mem_favored.mpr ⟨common,mixed,used⟩)))
      exact (Bool.false_ne_true (dead.symm.trans live)).elim
  have chosen := groups (block q.1 l) (block_spec.mpr ⟨l,common,active,rfl⟩)
  change requires (if choose (index l) then incident q.1.2 l else incident q.1.1 l) a at chosen
  cases side : choose (index l)
  · obtain ⟨m,hm,other⟩ := other_member rb (shape false r hr).2 l
    have found := chosen m (by simp only [side, Bool.false_eq_true, ↓reduceIte]; exact mem_incident.mpr ⟨r,hr,hl,hm,other⟩)
    exact Bool.false_ne_true ((clause_failed.mp badR m hm).symm.trans found)
  · obtain ⟨m,hm,other⟩ := other_member tb (shape true t ht).2 l
    have found := chosen m (by simp only [side, ↓reduceIte]; exact mem_incident.mpr ⟨t,ht,hlt,hm,other⟩)
    exact Bool.false_ne_true ((clause_failed.mp badT m hm).symm.trans found)

theorem plan_complete {q : Query} {s : Sample} {a : Nat → Bool} (shape : Normal q.1)
    (separated : Separated q.1 a) (pins : ∀ l ∈ q.2, l.eval a = false)
    (failsA : ∃ r ∈ q.1.1, r.eval a = false) (failsB : ∃ r ∈ q.1.2, r.eval a = false)
    (values : ∀ v ∈ impure q.1, assignment s v = a v) :
    Allocation.check (plan q s) = true := by
  classical
  let z := setFavored (favored q) a
  let select (n : Nat) := decide (∃ r ∈ q.1.1, decode n ∈ r ∧ r.eval a = false)
  have freeze (l : Literal Nat) (origin : l ∈ q.1.1.flatten ++ q.1.2.flatten) :
      Unate.flip l ∉ favored q := by
    intro fav
    exact favored_no_opposite fav (by simpa only [flip_flip] using origin)
  have unitA {l : Literal Nat} (seen : [l] ∈ q.1.1) : l.eval a = true := by
    obtain ⟨r,hr,bad⟩ := failsB
    apply Bool.eq_true_of_not_eq_false
    intro no
    have side : Clause.eval a [l] = false := by simp [Clause.eval_cons, no]
    have long := separated [l] seen r hr side bad
    have cap := (List.dedup_sublist ([l] ++ r)).length_le
    have small := (shape true r hr).1
    simp only [List.length_append, List.length_singleton] at cap
    omega
  have unitB {l : Literal Nat} (seen : [l] ∈ q.1.2) : l.eval a = true := by
    obtain ⟨r,hr,bad⟩ := failsA
    apply Bool.eq_true_of_not_eq_false
    intro no
    have side : Clause.eval a [l] = false := by simp [Clause.eval_cons, no]
    have long := separated r hr [l] seen bad side
    have cap := (List.dedup_sublist (r ++ [l])).length_le
    have small := (shape false r hr).1
    simp only [List.length_append, List.length_singleton] at cap
    omega
  have explicit {l : Literal Nat} (used : l ∈ fixed q.1 s) : l.eval a = true := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    simp [Literal.eval, values v hv]
  apply (Allocation.check_spec _).mpr
  refine ⟨z, select, ?_, ?_⟩
  · change requires (base q s) z
    intro l used
    rcases (base_spec (q := q) (s := s)).mp used with ((((atPin | ua) | ub) | set) | fav)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp atPin
      apply set_true
      · rw [flip_flip]
        exact fun h => (mem_favored.mp h).2.2 hj
      · exact Or.inl (by simp [eval_flip, pins j hj])
    · exact set_true (freeze l (List.mem_append_left _ (List.mem_flatten.mpr ⟨[l],ua,by simp⟩))) (Or.inl (unitA ua))
    · exact set_true (freeze l (List.mem_append_right _ (List.mem_flatten.mpr ⟨[l],ub,by simp⟩))) (Or.inl (unitB ub))
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp set
      apply set_true
      · exact fun h => (mem_favored.mp h).2.1 hv
      · simp [Literal.eval, values v hv]
    · exact set_true (freeze l (List.mem_append_left _ (mem_shared.mp (mem_favored.mp fav).1).1)) (Or.inr fav)
  · intro g hg
    obtain ⟨l, common, act, rfl⟩ := block_spec.mp hg
    have activeOld : (Unate.flip l).eval a = true := by
      rcases base_spec.mp act with ((((atPin | ua) | ub) | set) | fav)
      · obtain ⟨j,hj,same⟩ := List.mem_map.mp atPin
        exact same ▸ (by simp [eval_flip, pins j hj] : (Unate.flip j).eval a = true)
      · exact unitA ua
      · exact unitB ub
      · exact explicit set
      · exact (freeze l (List.mem_append_left _ (mem_shared.mp common).1) fav).elim
    have dead : l.eval a = false := by simpa [eval_flip] using activeOld
    change requires (if select (index l) then incident q.1.2 l else incident q.1.1 l) z
    by_cases leftBad : ∃ r ∈ q.1.1, l ∈ r ∧ r.eval a = false
    · simp only [select, decode_index, leftBad, decide_true, ↓reduceIte]
      obtain ⟨r,hr,hl,bad⟩ := leftBad
      intro m hm
      obtain ⟨t,ht,lt,mt,apart⟩ := mem_incident.mp hm
      have live : t.eval a = true := Bool.eq_true_of_not_eq_false fun fails =>
        ((Unate.long_iff (shape false r hr).1 (shape true t ht).1 (shape false r hr).2 (shape true t ht).2).mp
          (separated r hr t ht bad fails)).2.2 l hl lt
      exact set_true (freeze m (List.mem_append_right _ (List.mem_flatten.mpr ⟨t,ht,mt⟩)))
        (Or.inl (neighbor_truth (shape true t ht).1 lt mt apart dead live))
    · simp only [select, decode_index, leftBad, decide_false, Bool.false_eq_true, ↓reduceIte]
      intro m hm
      obtain ⟨t,ht,lt,mt,apart⟩ := mem_incident.mp hm
      have live : t.eval a = true := Bool.eq_true_of_not_eq_false (fun fails => leftBad ⟨t,ht,lt,fails⟩)
      exact set_true (freeze m (List.mem_append_left _ (List.mem_flatten.mpr ⟨t,ht,mt⟩)))
        (Or.inl (neighbor_truth (shape false t ht).1 lt mt apart dead live))

end CanonicalResidual.ProjectionWidth.Mixed

#print axioms CanonicalResidual.ProjectionWidth.Mixed.plan_sound
#print axioms CanonicalResidual.ProjectionWidth.Mixed.plan_complete
