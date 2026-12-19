import ResidualProbeSharedSeedMinimum

/-! Prune dominated records before they can participate in the next round of joins. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Minimum.Lists

open Cslib.Logic.PL ListTable

def contained (a b : Clause Nat) : Bool := a.all b.contains

theorem contained_iff {a b : Clause Nat} : contained a b = true ↔ a.toFinset ⊆ b.toFinset := by
  simp only [contained,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun sub _ h => List.mem_toFinset.mpr (sub _ (List.mem_toFinset.mp h)),
    fun sub _ h => List.mem_toFinset.mp (sub (List.mem_toFinset.mpr h))⟩

def improves (a b : Entry) : Bool := a.1 == b.1 && (contained a.2 b.2 && !contained b.2 a.2)

theorem improves_iff {a b : Entry} : improves a b = true ↔ a.1 = b.1 ∧ a.2.toFinset ⊂ b.2.toFinset := by
  simp only [improves,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,contained_iff]
  exact and_congr_right (fun _ => lt_iff_le_not_ge.symm)

def prune (rows : Rows) : Rows := rows.filter (fun b => !(rows.any fun a => improves a b))

theorem prune_sublist (rows : Rows) : (prune rows).Sublist rows := List.filter_sublist

theorem prune_iff {rows : Rows} {e : Entry} :
    e ∈ prune rows ↔ e ∈ rows ∧ ¬ ∃ q ∈ rows,q.1 = e.1 ∧ q.2.toFinset ⊂ e.2.toFinset := by
  simp only [prune,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.any_eq_true,improves_iff]

theorem prune_view (rows : Rows) : view (prune rows) = minimal (view rows) := by
  ext ⟨l,s⟩
  rw [view_iff,minimal_iff,view_iff]
  constructor
  · rintro ⟨r,kept,rfl⟩
    obtain ⟨used,uncut⟩ := prune_iff.mp kept
    refine ⟨⟨r,used,rfl⟩,?_⟩
    rintro ⟨t,sub,seen⟩
    obtain ⟨small,hs,rfl⟩ := view_iff.mp seen
    exact uncut ⟨(l,small),hs,rfl,sub⟩
  · rintro ⟨⟨r,used,rfl⟩,uncut⟩
    refine ⟨r,prune_iff.mpr ⟨used,?_⟩,rfl⟩
    rintro ⟨⟨other,small⟩,seen,same,sub⟩
    change other = l at same
    subst other
    exact uncut ⟨small.toFinset,sub,view_iff.mpr ⟨small,seen,rfl⟩⟩

theorem view_subset {a b : Rows} (included : a ⊆ b) : view a ⊆ view b := by
  rintro ⟨l,s⟩ used
  obtain ⟨r,hr,rfl⟩ := view_iff.mp used
  exact view_iff.mpr ⟨r,included hr,rfl⟩

def round (cap : Nat) (net : Network) (rows : Rows) : Rows := prune (advanceOf cap net rows)

theorem round_shape {cap : Nat} {net : Network} {rows : Rows} (inside : rows ⊆ lineBank cap net.1) :
    (round cap net rows).Nodup ∧ round cap net rows ⊆ lineBank cap net.1 :=
  ⟨(prune_sublist _).nodup (advance_shape inside).1,fun _ h => (advance_shape inside).2 ((prune_sublist _).subset h)⟩

theorem round_view {cap : Nat} {net : Network} {rows : Rows} (distinct : net.1.Nodup)
    (inside : rows ⊆ lineBank cap net.1) :
    view (round cap net rows) = minimal (advance cap net.1.toFinset net.2.toFinset (view rows)) := by
  rw [round,prune_view,advance_view distinct inside]

def reversible (old next : Rows) : Bool := next.all old.contains

theorem reversible_iff {old next : Rows} : reversible old next = true ↔ next ⊆ old := by
  simp only [reversible,List.all_eq_true,List.contains_iff_mem]
  rfl

theorem round_stable {cap : Nat} {net : Network} {old : Rows} (distinct : net.1.Nodup)
    (inside : old ⊆ lineBank cap net.1) (done : reversible old (round cap net old) = true) :
    Same (advance cap net.1.toFinset net.2.toFinset (view (round cap net old))) (view (round cap net old)) := by
  have link : Same (view (round cap net old)) (advance cap net.1.toFinset net.2.toFinset (view old)) := by
    rw [round_view distinct inside]
    exact minimal_same _
  have oldToNew : Covers (view old) (view (round cap net old)) :=
    Covers.of_subset (view_subset (reversible_iff.mp done))
  have newToOld : Covers (view (round cap net old)) (view old) := link.1.trans
    (Covers.of_subset Finset.subset_union_left)
  exact (advance_same ⟨newToOld,oldToNew⟩ cap net.1.toFinset net.2.toFinset).trans link.symm

def tick (cap : Nat) (net : Network) (state : State) : State :=
  if state.2 then state else
    let next := round cap net state.1
    (next,reversible state.1 next)

def init (cap : Nat) (net : Network) : State := (prune (startOf cap net.1),false)

def reduce (cap : Nat) (net : Network) : Rows := ((tick cap net)^[fuel cap net] (init cap net)).1

theorem init_shape (cap : Nat) (net : Network) :
    (init cap net).1.Nodup ∧ (init cap net).1 ⊆ lineBank cap net.1 :=
  ⟨(prune_sublist _).nodup (start_shape ..).1,fun _ h => (start_shape ..).2 ((prune_sublist _).subset h)⟩

theorem tick_shape {cap : Nat} {net : Network} {state : State} (unique : state.1.Nodup)
    (inside : state.1 ⊆ lineBank cap net.1) :
    (tick cap net state).1.Nodup ∧ (tick cap net state).1 ⊆ lineBank cap net.1 := by
  unfold tick
  split
  · exact ⟨unique,inside⟩
  · exact round_shape inside

theorem trace (cap : Nat) (net : Network) (distinct : net.1.Nodup) (n : Nat) :
    let state := (tick cap net)^[n] (init cap net)
    state.1.Nodup ∧ state.1 ⊆ lineBank cap net.1 ∧ Irredundant (view state.1) ∧
      Same (view state.1) ((advance cap net.1.toFinset net.2.toFinset)^[n] (start cap net.1.toFinset)) ∧
      (state.2 = true → Same (advance cap net.1.toFinset net.2.toFinset (view state.1)) (view state.1)) := by
  induction n with
  | zero =>
    change _ ∧ _ ∧ Irredundant (view (prune (startOf cap net.1))) ∧
      Same (view (prune (startOf cap net.1))) (start cap net.1.toFinset) ∧ (false = true → _)
    rw [prune_view,start_view]
    exact ⟨(init_shape ..).1,(init_shape ..).2,minimal_irredundant _,minimal_same _,by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    let old := (tick cap net)^[k] (init cap net)
    obtain ⟨unique,inside,irred,aligned,stable⟩ := ih
    have shape := tick_shape unique inside
    refine ⟨shape.1,shape.2,?_⟩
    change Irredundant (view (tick cap net old).1) ∧
      Same (view (tick cap net old).1)
        (advance cap net.1.toFinset net.2.toFinset ((advance cap net.1.toFinset net.2.toFinset)^[k] (start cap net.1.toFinset))) ∧
      ((tick cap net old).2 = true →
        Same (advance cap net.1.toFinset net.2.toFinset (view (tick cap net old).1)) (view (tick cap net old).1))
    by_cases done : old.2 = true
    · simp only [tick,done,ite_true]
      exact ⟨irred,(stable done).symm.trans (advance_same aligned cap net.1.toFinset net.2.toFinset),fun _ => stable done⟩
    · simp only [tick,ite_eq_right done]
      have eq := round_view distinct inside
      refine ⟨eq.symm ▸ minimal_irredundant _,?_⟩
      constructor
      · rw [eq]
        exact (minimal_same _).trans (advance_same aligned cap net.1.toFinset net.2.toFinset)
      · exact round_stable distinct inside

theorem reduce_view (cap : Nat) (q : Input) :
    view (reduce cap (prepare q)) = minimal (compile cap (vocabulary q.1 q.2) q.1) := by
  have distinct : (prepare q).1.Nodup := List.nodup_dedup _
  obtain ⟨_,_,irred,related,_⟩ := trace cap (prepare q) distinct (fuel cap (prepare q))
  apply same_irredundant_eq irred (minimal_irredundant _)
  apply Same.trans _ (minimal_same _).symm
  rw [compile,sweep_iterate]
  have namesSet : (prepare q).1.toFinset = vocabulary q.1 q.2 := by simp [prepare,names,vocabulary]
  have ruleSet : (prepare q).2.toFinset = rules q.1 := rfl
  rw [namesSet,ruleSet] at related
  unfold fuel at related
  rw [← List.toFinset_card_of_nodup distinct,namesSet] at related
  exact related

def cache (cap : Nat) (q : Input) : Bool × CNF Nat :=
  (Probe.emptyRow q.1,conflictsOf cap (names q) (reduce cap (prepare q)))

def batchMin (cap : Nat) (q : Input) : List Bool :=
  let done := cache cap q
  q.2.map (decision done.1 done.2)

theorem query_view (cap : Nat) (q : Input) (p : Clause Nat) :
    decision (cache cap q).1 (cache cap q).2 p = decision (ListTable.cache cap q).1 (ListTable.cache cap q).2 p := by
  have distinct : (names q).Nodup := List.nodup_dedup _
  have inside := (trace cap (prepare q) distinct (fuel cap (prepare q))).2.1
  change reduce cap (prepare q) ⊆ lineBank cap (names q) at inside
  have oldInside : ListTable.compiled cap (prepare q) ⊆ lineBank cap (names q) := ListTable.compiled_in_bank cap (prepare q) distinct
  rw [decision_eq,decision_eq]
  change decided (Probe.emptyRow q.1) (supports (conflictsOf cap (names q) (reduce cap (prepare q)))) p =
    decided (Probe.emptyRow q.1) (supports (conflictsOf cap (names q) (ListTable.compiled cap (prepare q)))) p
  rw [conflicts_view distinct (fun _ h => (bank_iff.mp (inside h)).2.2),reduce_view,
    conflicts_view distinct (fun _ h => (bank_iff.mp (oldInside h)).2.2),ListTable.compiled_view]
  exact decided_same (minimal_same _) cap (Probe.emptyRow q.1) p

theorem batch_view (cap : Nat) (q : Input) : batchMin cap q = ListTable.batchOf cap q := by
  apply List.map_congr_left
  exact fun p _ => query_view cap q p

end CanonicalResidual.Probe.SharedSeedConsequences.Minimum.Lists
