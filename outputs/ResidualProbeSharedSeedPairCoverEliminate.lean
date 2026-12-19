import ResidualProbeSharedSeedPairCoverAdditiveNative

/-! Exact budget decisions by eliminating one variable from its local cost tables. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate

open Cslib.Logic.PL Cslib.Complexity Function
open CoverPlateau (CostRows)

abbrev Table := List Nat × CostRows
abbrev Network := List Table

def names (ts : Network) : List Nat := (ts.flatMap Prod.fst).dedup

theorem mem_names {ts : Network} {x : Nat} : x ∈ names ts ↔ ∃ t ∈ ts, x ∈ t.1 := by
  simp [names,List.mem_flatMap]

def project (scope picked : List Nat) : List Nat := scope.filter picked.contains

def lookup (rows : CostRows) (key : List Nat) : Nat :=
  ((rows.find? fun r => r.1 == key).map Prod.snd).getD 0

def read (picked : List Nat) (t : Table) : Nat := lookup t.2 (project t.1 picked)

def energy (ts : Network) (picked : List Nat) : Nat := (ts.map (read picked)).sum

def Within (limit : Nat) (ts : Network) : Prop := ∃ picked, energy ts picked ≤ limit

theorem project_congr {scope a b : List Nat} (agree : ∀ x ∈ scope, x ∈ a ↔ x ∈ b) :
    project scope a = project scope b := by
  apply List.filter_congr
  intro x hx
  apply Bool.eq_iff_iff.mpr
  simpa only [List.contains_iff_mem] using agree x hx

theorem energy_congr {ts : Network} {a b : List Nat}
    (agree : ∀ x ∈ names ts, x ∈ a ↔ x ∈ b) : energy ts a = energy ts b := by
  unfold energy
  congr 1
  apply List.map_congr_left
  intro t ht
  unfold read
  rw [project_congr (fun x hx => agree x (mem_names.mpr ⟨t,ht,hx⟩))]

def tableOf (width : Nat) (scope : List Nat) (cost : List Nat → Nat) : Table :=
  (scope,(Pendant.alternatives width scope).map fun s => (s,cost s))

theorem tableOf_read {width : Nat} {scope picked : List Nat} {cost : List Nat → Nat}
    (fits : scope.length ≤ width) : read picked (tableOf width scope cost) = cost (project scope picked) := by
  let key := project scope picked
  let rows : CostRows := (Pendant.alternatives width scope).map fun s => (s,cost s)
  have keyIn : key ∈ Pendant.alternatives width scope := by
    rw [Pendant.alternatives_complete fits]
    exact List.mem_sublists'.mpr List.filter_sublist
  change ((rows.find? fun r => r.1 == key).map Prod.snd).getD 0 = cost key
  cases found : rows.find? (fun r => r.1 == key) with
  | none =>
    have member : (key,cost key) ∈ rows := List.mem_map_of_mem keyIn
    exact ((List.find?_eq_none.mp found _ member) (by simp)).elim
  | some row =>
    obtain ⟨s,_,eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    have selected : row.1 = key := beq_iff_eq.mp
      (List.find?_some (p := fun r : List Nat × Nat => r.1 == key) found)
    have same : s = key := (congrArg Prod.fst eq).trans selected
    simp [← eq,same]

def bucket (ts : Network) (v : Nat) : Network := ts.filter fun t => t.1.contains v

def outside (ts : Network) (v : Nat) : Network := ts.filter fun t => !t.1.contains v

theorem mem_bucket {ts : Network} {v : Nat} {t : Table} :
    t ∈ bucket ts v ↔ t ∈ ts ∧ v ∈ t.1 := by simp [bucket]

theorem mem_outside {ts : Network} {v : Nat} {t : Table} :
    t ∈ outside ts v ↔ t ∈ ts ∧ v ∉ t.1 := by simp [outside]

def boundary (ts : Network) (v : Nat) : List Nat := (names (bucket ts v)).filter (· != v)

theorem mem_boundary {ts : Network} {v x : Nat} :
    x ∈ boundary ts v ↔ x ∈ names (bucket ts v) ∧ x ≠ v := by simp [boundary]

theorem energy_split (ts : Network) (v : Nat) (picked : List Nat) :
    energy ts picked = energy (bucket ts v) picked + energy (outside ts v) picked := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    cases test : t.1.contains v <;>
      simp only [energy,bucket,outside,List.filter_cons,test,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.sum_cons] at ih ⊢ <;> omega

theorem length_split (ts : Network) (v : Nat) : (bucket ts v).length+(outside ts v).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    cases test : t.1.contains v <;>
      simp only [bucket,outside,List.filter_cons,test,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,ite_false,ite_true,List.length_cons] at ih ⊢ <;> omega

def branchCost (limit : Nat) (ts : Network) (v : Nat) (key : List Nat) : Nat :=
  min (limit+1) (min (energy (bucket ts v) key) (energy (bucket ts v) (v::key)))

def emit (limit width : Nat) (ts : Network) (v : Nat) : Table :=
  tableOf width (boundary ts v) (branchCost limit ts v)

theorem emit_rows {limit width : Nat} {ts : Network} {v : Nat}
    (fits : (boundary ts v).length ≤ width) :
    (emit limit width ts v).2.length ≤ 2^width := by
  change ((Pendant.alternatives width (boundary ts v)).map _).length ≤ _
  rw [List.length_map,Pendant.alternatives_complete fits,List.length_sublists']
  exact Nat.pow_le_pow_right (by decide) fits

theorem emit_entry {limit width : Nat} {ts : Network} {v : Nat} {r : List Nat × Nat}
    (fits : (boundary ts v).length ≤ width) (inside : r ∈ (emit limit width ts v).2) :
    r.1.Sublist (boundary ts v) ∧ r.2 ≤ limit+1 := by
  change r ∈ (Pendant.alternatives width (boundary ts v)).map _ at inside
  rw [Pendant.alternatives_complete fits] at inside
  obtain ⟨xs,member,rfl⟩ := List.mem_map.mp inside
  exact ⟨List.mem_sublists'.mp member,Nat.min_le_left ..⟩

private theorem past_agreement {ts : Network} {v : Nat} {a : List Nat}
    (choose : Bool) :
    let key := project (boundary ts v) a
    let changed := if choose then v::a else a.filter (· != v)
    let branch := if choose then v::key else key
    energy (bucket ts v) changed = energy (bucket ts v) branch ∧
      energy (outside ts v) changed = energy (outside ts v) a := by
  have absent : v ∉ project (boundary ts v) a := fun h =>
    (mem_boundary.mp (List.mem_filter.mp h).1).2 rfl
  have live {x : Nat} (hx : x ∈ names (bucket ts v)) (different : x ≠ v) :
      x ∈ project (boundary ts v) a ↔ x ∈ a := by
    simp [project,mem_boundary,hx,different]
  constructor <;> apply energy_congr
  · intro x hx
    by_cases self : x = v
    · subst x
      cases choose <;> simp [absent]
    · cases choose <;> simp [self,live hx self]
  · intro x hx
    obtain ⟨t,member,seen⟩ := mem_names.mp hx
    have different : x ≠ v := fun eq => (mem_outside.mp member).2 (eq ▸ seen)
    cases choose <;> simp [different]

theorem emit_exact {limit width : Nat} {ts : Network} {v : Nat}
    (fits : (boundary ts v).length ≤ width) :
    Within limit (emit limit width ts v :: outside ts v) ↔ Within limit ts := by
  have formula (a : List Nat) :
      energy (emit limit width ts v :: outside ts v) a =
        branchCost limit ts v (project (boundary ts v) a) + energy (outside ts v) a := by
    change read a (emit limit width ts v) + _ = _
    rw [emit,tableOf_read fits]
    rfl
  constructor
  · rintro ⟨a,ok⟩
    rw [formula] at ok
    let key := project (boundary ts v) a
    let left := energy (bucket ts v) key
    let right := energy (bucket ts v) (v::key)
    let rest := energy (outside ts v) a
    change min (limit+1) (min left right) + rest ≤ limit at ok
    have enough : min left right + rest ≤ limit := by omega
    by_cases order : left ≤ right
    · let changed := a.filter (· != v)
      have agreement : energy (bucket ts v) changed = left ∧
          energy (outside ts v) changed = rest := past_agreement false
      refine ⟨changed,?_⟩
      rw [energy_split ts v,agreement.1,agreement.2]
      simpa only [Nat.min_eq_left order] using enough
    · have less : right ≤ left := by omega
      have agreement : energy (bucket ts v) (v::a) = right ∧
          energy (outside ts v) (v::a) = rest := past_agreement true
      refine ⟨v::a,?_⟩
      rw [energy_split ts v,agreement.1,agreement.2]
      simpa only [Nat.min_eq_right less] using enough
  · rintro ⟨a,ok⟩
    refine ⟨a,?_⟩
    rw [formula]
    rw [energy_split ts v] at ok
    apply Nat.le_trans (Nat.add_le_add_right (Nat.min_le_right ..) _)
    by_cases picked : v ∈ a
    · have same : energy (bucket ts v) (v::a) = energy (bucket ts v) a := by
        apply energy_congr
        intro x _
        simp only [List.mem_cons]
        exact ⟨fun h => h.elim (fun eq => eq ▸ picked) id,.inr⟩
      have right := (past_agreement (ts := ts) (v := v) (a := a) true).1
      change energy (bucket ts v) (v::a) = _ at right
      rw [same] at right
      exact (Nat.add_le_add_right (Nat.min_le_right ..) _).trans (right ▸ ok)
    · have same : energy (bucket ts v) (a.filter (· != v)) = energy (bucket ts v) a := by
        apply energy_congr
        intro x _
        simp only [List.mem_filter,bne_iff_ne]
        exact ⟨And.left,fun h => ⟨h,fun eq => picked (eq ▸ h)⟩⟩
      have left := (past_agreement (ts := ts) (v := v) (a := a) false).1
      change energy (bucket ts v) (a.filter (· != v)) = _ at left
      rw [same] at left
      exact (Nat.add_le_add_right (Nat.min_le_left ..) _).trans (left ▸ ok)

def select (width : Nat) (ts : Network) : Option Nat :=
  (names ts).find? fun v => decide ((boundary ts v).length ≤ width)

theorem select_some {width : Nat} {ts : Network} {v : Nat} (found : select width ts = some v) :
    v ∈ names ts ∧ (boundary ts v).length ≤ width :=
  ⟨List.mem_of_find?_eq_some found,
    of_decide_eq_true (List.find?_some (p := fun x => decide ((boundary ts x).length ≤ width)) found)⟩

def advance (limit width : Nat) (ts : Network) : Network :=
  (select width ts).elim ts fun v => emit limit width ts v :: outside ts v

theorem advance_exact (limit width : Nat) (ts : Network) : Within limit (advance limit width ts) ↔ Within limit ts := by
  cases h : select width ts with
  | none => simp [advance,h]
  | some v => simpa only [advance,h,Option.elim_some] using emit_exact (limit := limit) (select_some h).2

theorem step_names {limit width : Nat} {ts : Network} {v : Nat} (there : v ∈ names ts) :
    names (emit limit width ts v :: outside ts v) ⊆ names ts ∧
      v ∉ names (emit limit width ts v :: outside ts v) ∧
      (names (emit limit width ts v :: outside ts v)).length < (names ts).length := by
  let result := names (emit limit width ts v :: outside ts v)
  have reach (x : Nat) (active : x ∈ result) : x ∈ names ts ∧ x ≠ v := by
    obtain ⟨t,member,inside⟩ := mem_names.mp active
    rcases List.mem_cons.mp member with rfl | outer
    · obtain ⟨b,belongs,seen⟩ := mem_names.mp (mem_boundary.mp inside).1
      exact ⟨mem_names.mpr ⟨b,(mem_bucket.mp belongs).1,seen⟩,(mem_boundary.mp inside).2⟩
    · exact ⟨mem_names.mpr ⟨t,(mem_outside.mp outer).1,inside⟩,
        fun eq => (mem_outside.mp outer).2 (eq ▸ inside)⟩
  have gone : v ∉ result := fun h => (reach v h).2 rfl
  have larger : v::result ⊆ names ts := by
    intro x hx
    exact (List.mem_cons.mp hx).elim (fun eq => eq ▸ there) (fun h => (reach x h).1)
  have fit := (List.nodup_cons.mpr ⟨gone,List.nodup_dedup _⟩).length_le_of_subset larger
  exact ⟨fun x h => (reach x h).1,gone,by simpa [result] using fit⟩

theorem step_count {limit width : Nat} {ts : Network} {v : Nat} (there : v ∈ names ts) :
    (emit limit width ts v :: outside ts v).length ≤ ts.length := by
  obtain ⟨t,member,seen⟩ := mem_names.mp there
  have has : t ∈ bucket ts v := mem_bucket.mpr ⟨member,seen⟩
  have positive : 0 < (bucket ts v).length :=
    List.length_pos_iff.mpr (List.ne_nil_of_mem has)
  have total := length_split ts v
  simp only [List.length_cons]
  omega

theorem advance_names (limit width : Nat) (ts : Network) :
    names (advance limit width ts) ⊆ names ts ∧
      (select width ts = none ∨ (names (advance limit width ts)).length < (names ts).length) := by
  cases h : select width ts with
  | none => simp [advance,h]
  | some v =>
    obtain ⟨sub,_,small⟩ := step_names (limit := limit) (select_some h).1 (width := width)
    simpa [advance,h] using And.intro sub small

def settle (limit width : Nat) (ts : Network) : Network :=
  (advance limit width)^[(names ts).length] ts

theorem settle_exact (limit width : Nat) (ts : Network) :
    Within limit (settle limit width ts) ↔ Within limit ts := by
  have iterated (n : Nat) : Within limit ((advance limit width)^[n] ts) ↔ Within limit ts := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',advance_exact,ih]
  exact iterated _

theorem settle_stuck (limit width : Nat) (ts : Network) :
    select width (settle limit width ts) = none := by
  have stopped (n : Nat) (current : Network) (fuel : (names current).length ≤ n) :
      select width ((advance limit width)^[n] current) = none := by
    induction n generalizing current with
    | zero =>
      have empty : names current = [] := List.length_eq_zero_iff.mp (by omega)
      simp [select,empty]
    | succ n ih =>
      rcases (advance_names limit width current).2 with no | smaller
      · have fixed : advance limit width current = current := by simp [advance,no]
        rw [Function.iterate_fixed fixed,no]
      · rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact stopped _ _ le_rfl

def decideWithin (width limit : Nat) (ts : Network) : Option Bool :=
  let result := settle limit width ts
  if (names result).isEmpty then some (decide (energy result [] ≤ limit)) else none

theorem decideWithin_exact {width limit : Nat} {ts : Network} {b : Bool}
    (found : decideWithin width limit ts = some b) : b = true ↔ Within limit ts := by
  let result := settle limit width ts
  cases h : (names result).isEmpty with
  | false => simp [decideWithin,result,h] at found
  | true =>
    have ok : decide (energy result [] ≤ limit) = b := by simpa [decideWithin,result,h] using found
    have empty : names result = [] := List.isEmpty_iff.mp h
    rw [← ok,decide_eq_true_eq,← settle_exact limit width ts]
    constructor
    · intro ready
      exact ⟨[],ready⟩
    · rintro ⟨a,value⟩
      have agree : energy result a = energy result [] := energy_congr (fun x hx => by simp [empty] at hx)
      exact agree ▸ value

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate
