import ResidualObligationSearch

/-! Apply a discovered repair by erasing its touched clauses. -/
namespace CanonicalResidual.Obligation

open Cslib Cslib.Complexity Cslib.Logic.PL Finset

def overwrite (plan : Row) (a : Nat → Bool) (v : Nat) : Bool :=
  if v ∈ names plan then decide ((v,true) ∈ plan) else a v

theorem overwrite_lit {plan : Row} (consistent : ¬ Tautological plan)
    {l : Literal Nat} (marked : l ∈ plan) (a : Nat → Bool) : overwrite plan a l.1 = l.2 := by
  obtain ⟨v,s⟩ := l
  have active : v ∈ names plan := mem_names.mpr ⟨s, marked⟩
  cases s
  · have no : (v,true) ∉ plan := fun both => consistent ⟨(v,false),marked,both⟩
    simp [overwrite, active, no]
  · simp [overwrite, active, marked]

theorem erase_exact {f : Key} {plan : Row} (consistent : ¬ Tautological plan) (safe : Safe f plan) :
    Sat (Separator.outside f (names plan)) ↔ Sat f := by
  constructor
  · rintro ⟨a,valid⟩
    refine ⟨overwrite plan a, ?_⟩
    intro row hr
    by_cases touches : row ∈ touched f (names plan)
    · obtain ⟨l,hl,hit⟩ := safe row touches
      exact ⟨l,hl,overwrite_lit consistent hit a⟩
    · obtain ⟨l,hl,yes⟩ := valid row (Finset.mem_sdiff.mpr ⟨hr,touches⟩)
      have no : l.1 ∉ names plan := fun active => touches (mem_touched.mpr ⟨hr,l,hl,active⟩)
      exact ⟨l,hl,by simp [overwrite,no,yes]⟩
  · rintro ⟨a,valid⟩
    exact ⟨a,fun row present => valid row (Finset.mem_sdiff.mp present).1⟩

def drop (rows : CNF Nat) (plan : Row) : CNF Nat :=
  rows.filter fun row => !(row.any fun lit => decide (lit.1 ∈ names plan))

theorem key_drop (rows : CNF Nat) (plan : Row) :
    keyOf (drop rows plan) = Separator.outside (keyOf rows) (names plan) := by
  ext r
  simp only [mem_keyOf, drop, List.mem_filter, Bool.not_eq_true', List.any_eq_false,
    Separator.outside, Finset.mem_sdiff]
  constructor
  · rintro ⟨c,⟨hc,away⟩,rfl⟩
    exact ⟨⟨c,hc,rfl⟩, fun yes =>
      let ⟨_,l,hl,used⟩ := mem_touched.mp yes
      away l (List.mem_toFinset.mp hl) (decide_eq_true used)⟩
  · rintro ⟨⟨c,hc,rfl⟩,away⟩
    exact ⟨c,⟨hc,fun l used hit => away
      (mem_touched.mpr ⟨mem_keyOf.mpr ⟨c,hc,rfl⟩,l,List.mem_toFinset.mpr used,
        of_decide_eq_true hit⟩)⟩,rfl⟩

theorem key_sat (rows : CNF Nat) : Sat (keyOf rows) ↔ rows.Satisfiable :=
  exists_congr (holds_keyOf rows)

def seedList (rows : CNF Nat) : List (Literal Nat) :=
  ((vars (keyOf rows)).sort (· ≤ ·)).flatMap fun v => [(v,true), (v,false)]

theorem mem_seedList {rows : CNF Nat} {l : Literal Nat} :
    l ∈ seedList rows ↔ l.1 ∈ vars (keyOf rows) := by
  rcases l with ⟨v,s⟩
  cases s <;> simp [seedList, List.mem_flatMap, Finset.mem_sort, Prod.mk.injEq]

theorem seedList_length (rows : CNF Nat) : (seedList rows).length = 2 * (vars (keyOf rows)).card := by
  simp only [seedList, List.length_flatMap]
  change (List.map (fun _ => 2) ((vars (keyOf rows)).sort (· ≤ ·))).sum = _
  rw [List.map_const', List.sum_replicate_nat]
  simp [Nat.mul_comm]

def findRepair (rows : CNF Nat) : Nat → Option Row
  | 0 => none
  | fuel+1 => (seedList rows).findSome? (fun l => search rows fuel {l})

theorem findRepair_sound {rows : CNF Nat} {cap : Nat} {plan : Row}
    (found : findRepair rows cap = some plan) :
    plan.Nonempty ∧ ¬ Tautological plan ∧ Safe (keyOf rows) plan ∧
      names plan ⊆ vars (keyOf rows) ∧ plan.card ≤ cap := by
  cases cap with
  | zero => simp [findRepair] at found
  | succ fuel =>
    obtain ⟨⟨v,s⟩, present, chosen⟩ := List.exists_of_findSome?_eq_some found
    have consistent : ¬ Tautological ({(v,s)} : Row) := by
      rintro ⟨l,one,two⟩
      obtain rfl := Finset.mem_singleton.mp one
      cases s <;> simp at two
    have active : names ({(v,s)} : Row) ⊆ vars (keyOf rows) := by
      simpa [names] using (mem_seedList.mp present)
    obtain ⟨includes, valid, safe, within, limit⟩ := search_sound consistent active chosen
    exact ⟨⟨(v,s),includes (Finset.mem_singleton_self _)⟩,valid,safe,within,by simpa [Nat.add_comm] using limit⟩

theorem findRepair_complete {rows : CNF Nat} {cap : Nat} {plan : Row}
    (picks : plan.Nonempty) (consistent : ¬ Tautological plan) (safe : Safe (keyOf rows) plan)
    (sub : names plan ⊆ vars (keyOf rows)) (limit : plan.card ≤ cap) :
    ∃ out, findRepair rows cap = some out := by
  cases cap with
  | zero =>
    have pos := Finset.card_pos.mpr picks
    omega
  | succ fuel =>
    obtain ⟨l,chosen⟩ := picks
    have active : l ∈ seedList rows := mem_seedList.mpr (sub (mem_names.mpr ⟨l.2,chosen⟩))
    have cap : plan.card ≤ ({l} : Row).card + fuel := by simpa [Nat.add_comm] using limit
    obtain ⟨r,success⟩ := search_complete (Finset.singleton_subset_iff.mpr chosen) consistent safe cap
    cases result : findRepair rows (fuel+1) with
    | some out => exact ⟨out,rfl⟩
    | none =>
      have none : (seedList rows).findSome? (fun s => search rows fuel {s}) = none := result
      have missing := List.findSome?_eq_none_iff.mp none l active
      rw [success] at missing
      contradiction

theorem drop_sat {rows : CNF Nat} {cap : Nat} {plan : Row} (found : findRepair rows cap = some plan) :
    (drop rows plan).Satisfiable ↔ rows.Satisfiable := by
  have cert := findRepair_sound found
  rw [← key_sat, ← key_sat rows, key_drop]
  exact erase_exact cert.2.1 cert.2.2.1

theorem drop_decreases {rows : CNF Nat} {cap : Nat} {plan : Row}
    (found : findRepair rows cap = some plan) :
    (vars (keyOf (drop rows plan))).card < (vars (keyOf rows)).card := by
  have cert := findRepair_sound found
  obtain ⟨l, marked⟩ := cert.1
  have v : l.1 ∈ names plan := mem_names.mpr ⟨l.2, marked⟩
  rw [key_drop]
  apply (Finset.card_le_card (Separator.vars_outside_subset _ _)).trans_lt
  apply (Finset.card_le_card (t := (vars (keyOf rows)).erase l.1) ?_).trans_lt
    (Finset.card_erase_lt_of_mem (cert.2.2.2.1 v))
  intro w hw
  obtain ⟨used, untouched⟩ := Finset.mem_sdiff.mp hw
  exact Finset.mem_erase.mpr ⟨fun same => untouched (same.symm ▸ v),used⟩

def reduce (cap : Nat) : Nat → CNF Nat → CNF Nat
  | 0, rows => rows
  | fuel+1, rows =>
    match findRepair rows cap with
    | none => rows
    | some plan => reduce cap fuel (drop rows plan)

theorem reduce_sat (cap fuel : Nat) (rows : CNF Nat) :
    (reduce cap fuel rows).Satisfiable ↔ rows.Satisfiable := by
  induction fuel generalizing rows with
  | zero => rfl
  | succ fuel ih =>
    cases found : findRepair rows cap with
    | none => simp only [reduce, found]
    | some plan => simpa only [reduce,found] using (ih (drop rows plan)).trans (drop_sat found)

theorem reduce_subset (cap fuel : Nat) (rows : CNF Nat) :
    ∀ row ∈ reduce cap fuel rows, row ∈ rows := by
  induction fuel generalizing rows with
  | zero => exact fun _ used => used
  | succ fuel ih =>
    cases found : findRepair rows cap with
    | none => simp only [reduce,found,imp_self,implies_true]
    | some plan =>
      intro c present
      have next : c ∈ reduce cap fuel (drop rows plan) := by simpa only [reduce,found] using present
      exact List.mem_of_mem_filter (ih _ c next)

def logCap (rows : CNF Nat) : Nat := Nat.log2 ((vars (keyOf rows)).card + 1)

theorem logCap_power_bound (rows : CNF Nat) : 2 ^ logCap rows ≤ (vars (keyOf rows)).card + 1 :=
  Nat.log2_self_le (Nat.succ_ne_zero _)

def cleanRows (rows : CNF Nat) : CNF Nat :=
  rows.filter (fun c => decide (¬ Tautological c.toFinset))

theorem key_cleanRows (rows : CNF Nat) : keyOf (cleanRows rows) = encode rows := by
  ext r
  rw [mem_keyOf]
  simp only [cleanRows, List.mem_filter, decide_eq_true_eq, encode, Finset.mem_filter,
    Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨c,⟨present,clean⟩,rfl⟩
    exact ⟨⟨c,present,rfl⟩,clean⟩
  · rintro ⟨⟨c,present,rfl⟩,clean⟩
    exact ⟨c,⟨present,clean⟩,rfl⟩

theorem cleanRows_sat (rows : CNF Nat) : (cleanRows rows).Satisfiable ↔ rows.Satisfiable := by
  rw [← key_sat, key_cleanRows, sat_encode]

def preprocess (rows : CNF Nat) : CNF Nat :=
  let clean := cleanRows rows
  reduce (logCap clean) (vars (keyOf clean)).card clean

theorem preprocess_sat (rows : CNF Nat) : (preprocess rows).Satisfiable ↔ rows.Satisfiable :=
  (reduce_sat _ _ _).trans (cleanRows_sat rows)

def decideWithRepairs (cutCap : Nat) (rows : CNF Nat) : Bool :=
  (rows.all fun c => decide (c.length ≤ 3)) &&
    Separator.decideWithCuts cutCap (preprocess rows)

theorem decideWithRepairs_correct (cutCap : Nat) (rows : CNF Nat) :
    decideWithRepairs cutCap rows = true ↔ rows ∈ ThreeSAT := by
  simp only [decideWithRepairs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Separator.decideWithCuts_correct]
  change (_ ∧ ((∀ c ∈ preprocess rows, c.length ≤ 3) ∧ (preprocess rows).Satisfiable)) ↔
    ((∀ c ∈ rows, c.length ≤ 3) ∧ rows.Satisfiable)
  constructor
  · rintro ⟨width, _, sat⟩
    exact ⟨width,(preprocess_sat rows).mp sat⟩
  · rintro ⟨width,sat⟩
    exact ⟨width, fun c present => width c (List.mem_of_mem_filter (reduce_subset _ _ _ c present)),
      (preprocess_sat rows).mpr sat⟩

end CanonicalResidual.Obligation

#print axioms CanonicalResidual.Obligation.erase_exact
#print axioms CanonicalResidual.Obligation.findRepair_sound
#print axioms CanonicalResidual.Obligation.findRepair_complete
#print axioms CanonicalResidual.Obligation.logCap_power_bound
#print axioms CanonicalResidual.Obligation.decideWithRepairs_correct
