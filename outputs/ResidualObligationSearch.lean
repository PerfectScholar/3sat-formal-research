import ResidualSeparatorSearch

/-! Branch on the missing support of a touched clause. At least one slot
of that clause is already assigned, leaving at most two choices in 3-CNF. -/
namespace CanonicalResidual.Obligation

open Cslib Cslib.Complexity Cslib.Logic.PL Finset

def names (plan : Row) : Finset Nat := plan.image Prod.fst

theorem mem_names {plan : Row} {v : Nat} :
    v ∈ names plan ↔ ∃ s : Bool, (v,s) ∈ plan := by
  simp only [names, Finset.mem_image]
  constructor
  · rintro ⟨⟨w,s⟩, chosen, rfl⟩
    exact ⟨s, chosen⟩
  · rintro ⟨s, chosen⟩
    exact ⟨(v,s), chosen, rfl⟩

@[simp] theorem names_insert (lit : Literal Nat) (plan : Row) :
    names (insert lit plan) = insert lit.1 (names plan) :=
  Finset.image_insert _ _ _

def Safe (f : Key) (plan : Row) : Prop :=
  ∀ r ∈ touched f (names plan), ∃ l ∈ r, l ∈ plan

def keyOf (rows : CNF Nat) : Key := rows.toFinset.image List.toFinset

theorem mem_keyOf {rows : CNF Nat} {row : Row} :
    row ∈ keyOf rows ↔ ∃ c ∈ rows, c.toFinset = row := by
  simp [keyOf]

theorem holds_keyOf (rows : CNF Nat) (a : Nat → Bool) :
    Holds a (keyOf rows) ↔ rows.eval a = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro yes c hc
    obtain ⟨l, hl, eq⟩ := yes c.toFinset (mem_keyOf.mpr ⟨c,hc,rfl⟩)
    exact (Clause.eval_eq_true_iff _ _).mpr ⟨l,List.mem_toFinset.mp hl,eq⟩
  · rintro yes row hr
    obtain ⟨c, hc, rfl⟩ := mem_keyOf.mp hr
    obtain ⟨l, used, eq⟩ := (Clause.eval_eq_true_iff _ _).mp (yes c hc)
    exact ⟨l,List.mem_toFinset.mpr used,eq⟩

def bad (plan : Row) (c : Clause Nat) : Bool :=
  (c.any fun l => decide (l.1 ∈ names plan)) && !(c.any fun l => decide (l ∈ plan))

theorem bad_iff {plan : Row} {c : Clause Nat} :
    bad plan c = true ↔ (∃ l ∈ c, l.1 ∈ names plan) ∧ ∀ l ∈ c, l ∉ plan := by
  simp [bad, List.any_eq_true]

def unmet (rows : CNF Nat) (plan : Row) : Option (Clause Nat) := rows.find? (bad plan)

theorem unmet_none {rows : CNF Nat} {plan : Row} (none : unmet rows plan = none) :
    Safe (keyOf rows) plan := by
  intro row present
  obtain ⟨hr, seed, hl, hs⟩ := mem_touched.mp present
  obtain ⟨c, hc, rfl⟩ := mem_keyOf.mp hr
  classical
  by_contra no
  have badRow : bad plan c = true := bad_iff.mpr
    ⟨⟨seed,List.mem_toFinset.mp hl,hs⟩, fun l h picked => no ⟨l,List.mem_toFinset.mpr h,picked⟩⟩
  have absent := List.find?_eq_none.mp none c hc
  simp [badRow] at absent

theorem unmet_some {rows : CNF Nat} {plan : Row} {c : Clause Nat}
    (someRow : unmet rows plan = some c) : c ∈ rows ∧ bad plan c = true :=
  ⟨List.mem_of_find?_eq_some someRow, List.find?_some (p := bad plan) someRow⟩

def choices (plan : Row) (c : Clause Nat) : Clause Nat :=
  c.filter fun l => decide (l.1 ∉ names plan)

theorem choices_iff {plan : Row} {c : Clause Nat} {l : Literal Nat} :
    l ∈ choices plan c ↔ l ∈ c ∧ l.1 ∉ names plan := by simp [choices]

theorem choices_count {plan : Row} {c : Clause Nat} (width : c.length ≤ 3)
    (touchedRow : bad plan c = true) : (choices plan c).length ≤ 2 := by
  obtain ⟨l, used, active⟩ := (bad_iff.mp touchedRow).1
  have shorter : (choices plan c).length < c.length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨l,used,by simp [active]⟩
  omega

def search (rows : CNF Nat) : Nat → Row → Option Row
  | 0, plan =>
    match unmet rows plan with
    | none => some plan
    | some _ => none
  | fuel + 1, plan =>
    match unmet rows plan with
    | none => some plan
    | some c => (choices plan c).findSome? (fun l => search rows fuel (insert l plan))

private theorem fresh_consistent {plan : Row} {l : Literal Nat}
    (consistent : ¬ Tautological plan) (fresh : l.1 ∉ names plan) :
    ¬ Tautological (insert l plan) := by
  rintro ⟨w, first, second⟩
  rcases Finset.mem_insert.mp first with eq | old
  · subst w
    have opp := Finset.mem_insert.mp second
    rcases opp with eq | old
    · have phase := congrArg Prod.snd eq
      cases s : l.2 <;> simp [s] at phase
    · exact fresh (mem_names.mpr ⟨_,old⟩)
  · rcases Finset.mem_insert.mp second with eq | prior
    · have same := congrArg Prod.fst eq
      exact fresh (same ▸ mem_names.mpr ⟨_,old⟩)
    · exact consistent ⟨w,old,prior⟩

private theorem chosen_active {rows : CNF Nat} {c : Clause Nat} {l : Literal Nat}
    (row : c ∈ rows) (lit : l ∈ c) : l.1 ∈ vars (keyOf rows) :=
  mem_vars.mpr ⟨c.toFinset,mem_keyOf.mpr ⟨c,row,rfl⟩,l.2,List.mem_toFinset.mpr lit⟩

theorem search_sound {rows : CNF Nat} {fuel : Nat} {plan out : Row}
    (consistent : ¬ Tautological plan) (active : names plan ⊆ vars (keyOf rows))
    (found : search rows fuel plan = some out) :
    plan ⊆ out ∧ ¬ Tautological out ∧ Safe (keyOf rows) out ∧
      names out ⊆ vars (keyOf rows) ∧ out.card ≤ plan.card + fuel := by
  induction fuel generalizing plan with
  | zero =>
    cases needed : unmet rows plan with
    | none =>
      have equal : plan = out := by simpa [search, needed] using found
      subst out
      exact ⟨Finset.Subset.refl _,consistent,unmet_none needed,active,by simp⟩
    | some c => simp [search, needed] at found
  | succ fuel ih =>
    cases needed : unmet rows plan with
    | none =>
      have equal : plan = out := by simpa [search, needed] using found
      subst out
      exact ⟨Finset.Subset.refl _,consistent,unmet_none needed,active,by omega⟩
    | some c =>
      have step : (choices plan c).findSome? (fun l => search rows fuel (insert l plan)) = some out := by
        simpa only [search, needed] using found
      obtain ⟨l, listed, branch⟩ := List.exists_of_findSome?_eq_some step
      obtain ⟨hit, fresh⟩ := choices_iff.mp listed
      have nextConsistent := fresh_consistent consistent fresh
      have nextActive : names (insert l plan) ⊆ vars (keyOf rows) := by
        rw [names_insert, Finset.insert_subset_iff]
        exact ⟨chosen_active (unmet_some needed).1 hit, active⟩
      obtain ⟨contains, valid, safe, sub, cap⟩ := ih nextConsistent nextActive branch
      have size := Finset.card_insert_le (a := l) (s := plan)
      exact ⟨fun _ old => contains (Finset.mem_insert_of_mem old),valid,safe,sub,by omega⟩

private theorem extension_choice {rows : CNF Nat} {plan target : Row} {c : Clause Nat}
    (needed : unmet rows plan = some c) (sub : plan ⊆ target)
    (consistent : ¬ Tautological target) (safe : Safe (keyOf rows) target) :
    ∃ l ∈ choices plan c, l ∈ target := by
  obtain ⟨inRows, badRow⟩ := unmet_some needed
  obtain ⟨⟨p, hp, marked⟩, misses⟩ := bad_iff.mp badRow
  have relevant : c.toFinset ∈ touched (keyOf rows) (names target) :=
    mem_touched.mpr ⟨mem_keyOf.mpr ⟨c,inRows,rfl⟩,p,List.mem_toFinset.mpr hp,
      Finset.image_mono Prod.fst sub marked⟩
  obtain ⟨l, hl, chosen⟩ := safe _ relevant
  have raw := List.mem_toFinset.mp hl
  refine ⟨l,choices_iff.mpr ⟨raw, ?_⟩,chosen⟩
  intro known
  obtain ⟨s, set⟩ := mem_names.mp known
  by_cases same : s = l.2
  · have eq : (l.1,s) = l := Prod.ext rfl same
    exact misses l raw (eq ▸ set)
  · have opposite (a b : Bool) (different : a ≠ b) : a = (!b) := by
      cases a <;> cases b <;> simp_all
    have opp : s = (!l.2) := opposite s l.2 same
    exact consistent ⟨l,chosen,opp ▸ sub set⟩

theorem search_complete {rows : CNF Nat} {fuel : Nat} {plan target : Row}
    (sub : plan ⊆ target) (consistent : ¬ Tautological target)
    (safe : Safe (keyOf rows) target) (cap : target.card ≤ plan.card + fuel) :
    ∃ out, search rows fuel plan = some out := by
  induction fuel generalizing plan with
  | zero =>
    cases needed : unmet rows plan with
    | none => exact ⟨plan, by simp [search,needed]⟩
    | some c =>
      obtain ⟨l, listed, chosen⟩ := extension_choice needed sub consistent safe
      have already := (Finset.eq_of_subset_of_card_le sub (by simpa using cap)).symm ▸ chosen
      exact ((choices_iff.mp listed).2 (mem_names.mpr ⟨l.2,already⟩)).elim
  | succ fuel ih =>
    cases needed : unmet rows plan with
    | none => exact ⟨plan, by simp [search,needed]⟩
    | some c =>
      obtain ⟨l, listed, chosen⟩ := extension_choice needed sub consistent safe
      have nextSub : insert l plan ⊆ target := Finset.insert_subset_iff.mpr ⟨chosen,sub⟩
      have virgin : l ∉ plan := fun h => (choices_iff.mp listed).2 (mem_names.mpr ⟨l.2,h⟩)
      obtain ⟨out, found⟩ := ih nextSub (by rw [Finset.card_insert_of_notMem virgin]; omega)
      cases status : search rows (fuel+1) plan with
      | some result => exact ⟨result,rfl⟩
      | none =>
        have no : (choices plan c).findSome? (fun x => search rows fuel (insert x plan)) = none := by
          simpa only [search, needed] using status
        have noBranch := List.findSome?_eq_none_iff.mp no l listed
        rw [found] at noBranch
        contradiction

def calls (rows : CNF Nat) : Nat → Row → Nat
  | 0, _ => 1
  | fuel + 1, plan =>
    match unmet rows plan with
    | none => 1
    | some c => 1 + ((choices plan c).map (fun l => calls rows fuel (insert l plan))).sum

private theorem sum_le_length_mul (xs : List Nat) (bound : Nat)
    (each : ∀ x ∈ xs, x ≤ bound) : xs.sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := each x (by simp)
    have rest := ih (fun y used => each y (by simp [used]))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem calls_bound (rows : CNF Nat) (width : ∀ c ∈ rows, c.length ≤ 3)
    (fuel : Nat) (plan : Row) : calls rows fuel plan + 1 ≤ 2^(fuel+1) := by
  induction fuel generalizing plan with
  | zero => change 2 ≤ 2; exact le_rfl
  | succ fuel ih =>
    cases needed : unmet rows plan with
    | none =>
      have power : 1 ≤ 2^(fuel+1) := Nat.one_le_pow _ _ (by decide)
      simpa only [calls, needed, pow_succ] using Nat.mul_le_mul_right 2 power
    | some c =>
      have count := choices_count (width c (unmet_some needed).1) (unmet_some needed).2
      have tally := sum_le_length_mul ((choices plan c).map (fun l => calls rows fuel (insert l plan)))
        (2^(fuel+1)-1) (by
          intro x hx
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
          have bound := ih (insert l plan)
          omega)
      rw [List.length_map] at tally
      have paid := tally.trans (Nat.mul_le_mul_right (2^(fuel+1)-1) count)
      have power : 1 ≤ 2^(fuel+1) := Nat.one_le_pow _ _ (by decide)
      simp only [calls, needed, pow_succ]
      omega

end CanonicalResidual.Obligation

#print axioms CanonicalResidual.Obligation.search_sound
#print axioms CanonicalResidual.Obligation.search_complete
#print axioms CanonicalResidual.Obligation.calls_bound
