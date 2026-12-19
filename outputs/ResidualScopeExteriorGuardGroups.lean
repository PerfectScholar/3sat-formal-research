import ResidualScopeExteriorConflictComponents

/-! Equal inside clauses share the conjunction of their exterior guards. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardGroups

open Cslib.Logic.PL Cslib.Complexity

abbrev Query := Polarity.Query

def keys (q : Query) : List (Clause Nat) := (ConflictComponents.potential q).dedup

def group (q : Query) (key : Clause Nat) : CNF Nat :=
  q.1.filter (fun r => inner q.2 r == key)

def guards (q : Query) (key : Clause Nat) : CNF Nat := (group q key).map (outer q.2)

def guardNarrow (g : CNF Nat) : Bool := g.all (fun r => decide (r.length ≤ 2))

def forced (q : Query) (key : Clause Nat) : Bool :=
  let g := guards q key
  guardNarrow g && !TwoSAT.solve g

def promoted (q : Query) : CNF Nat := (keys q).filter (forced q)

def untouched (q : Query) (ps : CNF Nat) : CNF Nat :=
  q.1.filter (fun r => !ps.contains (inner q.2 r))

def reduce (q : Query) : CNF Nat :=
  let ps := promoted q
  ps ++ untouched q ps

theorem mem_keys {q : Query} {key : Clause Nat} : key ∈ keys q ↔ ∃ r ∈ q.1, inner q.2 r = key := by
  simp only [keys,ConflictComponents.potential,List.mem_dedup,List.mem_map]

theorem mem_group {q : Query} {key r : Clause Nat} : r ∈ group q key ↔ r ∈ q.1 ∧ inner q.2 r = key := by
  simp [group]

theorem guardNarrow_exact (g : CNF Nat) : guardNarrow g = true ↔ ∀ r ∈ g, (r : Clause Nat).length ≤ 2 := by
  simp [guardNarrow,List.all_eq_true]

theorem forced_exact (q : Query) (key : Clause Nat) : forced q key = true ↔
    (∀ r ∈ guards q key, (r : Clause Nat).length ≤ 2) ∧ ¬ (guards q key).Satisfiable := by
  simp only [forced,Bool.and_eq_true,guardNarrow_exact,Bool.not_eq_true',Bool.eq_false_iff]
  refine and_congr_right (fun narrow => not_congr ?_)
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right narrow]

private theorem blend_self (s : List Nat) (a : Nat → Bool) : blend s a a = a := by
  funext v
  simp [blend]

theorem row_eval (s : List Nat) (a : Nat → Bool) (r : Clause Nat) :
    r.eval a = ((inner s r).eval a || (outer s r).eval a) := by
  simpa only [blend_self] using eval_blend s a a r

theorem group_eval (q : Query) (key : Clause Nat) (a : Nat → Bool) :
    (group q key).eval a = (key.eval a || (guards q key).eval a) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true]
  constructor
  · intro all
    by_cases yes : key.eval a = true
    · exact Or.inl yes
    · apply Or.inr
      apply (CNF.eval_eq_true_iff ..).mpr
      intro guard included
      obtain ⟨r,found,rfl⟩ := List.mem_map.mp included
      have sat := (CNF.eval_eq_true_iff ..).mp all r found
      rw [row_eval q.2,(mem_group.mp found).2] at sat
      rw [Bool.or_eq_true] at sat
      exact sat.resolve_left yes
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r included
    rw [row_eval q.2,(mem_group.mp included).2,Bool.or_eq_true]
    exact yes.elim Or.inl (fun h => Or.inr ((CNF.eval_eq_true_iff ..).mp h _ (List.mem_map_of_mem included)))

theorem group_forced_eval {q : Query} {key : Clause Nat} (yes : forced q key = true) (a : Nat → Bool) :
    (group q key).eval a = key.eval a := by
  have no : (guards q key).eval a = false := Bool.eq_false_of_not_eq_true (fun sat =>
    ((forced_exact q key).mp yes).2 ⟨a,sat⟩)
  rw [group_eval,no,Bool.or_false]

theorem guard_width_of_nonempty_key {q : Query} (wide : WidthThree q.1) {key : Clause Nat} (nonempty : key ≠ []) :
    guardNarrow (guards q key) = true := by
  apply (guardNarrow_exact _).mpr
  intro r seen
  obtain ⟨c,used,rfl⟩ := List.mem_map.mp seen
  obtain ⟨belongs,innerIsKey⟩ := mem_group.mp used
  have full := wide c belongs
  have positive : 0 < (inner q.2 c).length := List.length_pos_iff.mpr (innerIsKey ▸ nonempty)
  have sum : c.length = (inner q.2 c).length + (outer q.2 c).length := by
    simpa [inner,outer,List.countP_eq_length_filter] using
      List.length_eq_countP_add_countP (l := c) (fun l : Literal Nat => q.2.contains l.1)
  omega

theorem group_is_inner_iff {q : Query} {key : Clause Nat} (live : key ∈ keys q)
    (falsifiable : ∃ x : Nat → Bool, key.eval x = false) :
    (∀ a : Nat → Bool, (group q key).eval a = key.eval a) ↔ ¬ (guards q key).Satisfiable := by
  constructor
  · intro exact_ ⟨a,yes⟩
    obtain ⟨x,no⟩ := falsifiable
    let u := blend q.2 x a
    have innerFalse : key.eval u = false := by
      rw [← no]
      apply Clause.eval_congr
      intro l used
      obtain ⟨r,_,projection⟩ := mem_keys.mp live
      rw [← projection] at used
      have inside : l.1 ∈ q.2 := List.contains_iff_mem.mp (List.mem_filter.mp used).2
      simp [u,blend,inside]
    have outerTrue : (guards q key).eval u = true := by
      have same : (guards q key).eval u = (guards q key).eval a := by
        apply CNF.eval_congr
        intro v put
        obtain ⟨r,used,b,lit⟩ := CNF.mem_vars.mp put
        obtain ⟨c,_,rfl⟩ := List.mem_map.mp used
        have outside : v ∉ q.2 := by simpa [outer] using (List.mem_filter.mp lit).2
        simp [u,blend,outside]
      exact same.trans yes
    have eq := exact_ u
    rw [group_eval,innerFalse,outerTrue] at eq
    contradiction
  · intro no a
    have outerFalse : (guards q key).eval a = false :=
      Bool.eq_false_of_not_eq_true (fun sat => no ⟨a,sat⟩)
    rw [group_eval,outerFalse,Bool.or_false]

theorem reduce_eval (q : Query) (a : Nat → Bool) : (reduce q).eval a = q.1.eval a := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro all
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    by_cases h : inner q.2 r ∈ promoted q
    · have inside := (CNF.eval_eq_true_iff ..).mp all _ (List.mem_append_left _ h)
      rw [row_eval q.2,inside,Bool.true_or]
    · have remains : r ∈ untouched q (promoted q) := List.mem_filter.mpr ⟨used,by simp [h]⟩
      exact (CNF.eval_eq_true_iff ..).mp all r (List.mem_append_right _ remains)
  · intro all
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    rcases List.mem_append.mp used with yes | kept
    · have known := (List.mem_filter.mp yes).2
      rw [← group_forced_eval known a]
      exact (CNF.eval_eq_true_iff ..).mpr (fun c hc =>
        (CNF.eval_eq_true_iff ..).mp all c (mem_group.mp hc).1)
    · exact (CNF.eval_eq_true_iff ..).mp all r (List.mem_filter.mp kept).1

theorem universal_reduce (q : Query) : Universal (reduce q) q.2 ↔ Universal q.1 q.2 := by
  simp only [Universal,reduce_eval]

theorem fails_reduce (q : Query) (a : Nat → Bool) : Fails (reduce q) q.2 a ↔ Fails q.1 q.2 a := by
  simp only [Fails,reduce_eval]

theorem sat_reduce (q : Query) : (reduce q).Satisfiable ↔ q.1.Satisfiable := by
  simp only [CNF.Satisfiable,reduce_eval]

private theorem inner_stable (s : List Nat) (r : Clause Nat) : inner s (inner s r) = inner s r := by
  simp only [inner,List.filter_filter,Bool.and_self]

theorem potential_mem_reduce (q : Query) (key : Clause Nat) :
    key ∈ ConflictComponents.potential (reduce q,q.2) ↔ key ∈ ConflictComponents.potential q := by
  constructor
  · intro in_
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp in_
    rcases List.mem_append.mp used with mark | stays
    · obtain ⟨c,hc,rfl⟩ := mem_keys.mp (List.mem_filter.mp mark).1
      rw [inner_stable]
      exact List.mem_map_of_mem hc
    · exact List.mem_map_of_mem (List.mem_filter.mp stays).1
  · intro used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    by_cases h : inner q.2 r ∈ promoted q
    · have kept : inner q.2 r ∈ reduce q := List.mem_append_left _ h
      exact List.mem_map.mpr ⟨inner q.2 r,kept,inner_stable _ _⟩
    · have kept : r ∈ untouched q (promoted q) := List.mem_filter.mpr ⟨hr,by simp [h]⟩
      exact List.mem_map.mpr ⟨r,List.mem_append_right _ kept,rfl⟩

theorem arcs_reduce (q : Query) (l r : Literal Nat) :
    (ConflictComponents.potential (reduce q,q.2)).Implies l r ↔ (ConflictComponents.potential q).Implies l r := by
  simp only [CNF.Implies,potential_mem_reduce]

theorem binaryInside_reduce (q : Query) :
    Polarity.binaryInside (reduce q) q.2 = true ↔ Polarity.binaryInside q.1 q.2 = true := by
  rw [Polarity.binaryInside_exact,Polarity.binaryInside_exact]
  constructor
  · intro narrow r used
    have old : inner q.2 r ∈ ConflictComponents.potential q := List.mem_map_of_mem used
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp ((potential_mem_reduce q _).mpr old)
    rw [← eq]
    exact narrow c hc
  · intro narrow r used
    have fresh : inner q.2 r ∈ ConflictComponents.potential (reduce q,q.2) := List.mem_map_of_mem used
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp ((potential_mem_reduce q _).mp fresh)
    rw [← eq]
    exact narrow c hc

theorem literal_origin {q : Query} {r : Clause Nat} {l : Literal Nat}
    (row : r ∈ reduce q) (used : l ∈ r) : ∃ c ∈ q.1, l ∈ c := by
  rcases List.mem_append.mp row with promote | keep
  · obtain ⟨c,hc,rfl⟩ := mem_keys.mp (List.mem_filter.mp promote).1
    exact ⟨c,hc,(List.mem_filter.mp used).1⟩
  · exact ⟨r,(List.mem_filter.mp keep).1,used⟩

theorem bipolar_reduce_le (q : Query) : (Polarity.bipolar (reduce q) q.2).length ≤
    (Polarity.bipolar q.1 q.2).length := by
  have transfer (v : Nat) (sign : Bool) (hit : PureSweep.occurs (reduce q) (v,sign) = true) :
      PureSweep.occurs q.1 (v,sign) = true := by
    obtain ⟨r,used,lit⟩ := (PureSweep.occurs_iff ..).mp hit
    exact (PureSweep.occurs_iff ..).mpr (literal_origin used lit)
  have distinct (f : CNF Nat) : (Polarity.bipolar f q.2).Nodup :=
    List.filter_sublist.nodup (CNF.nodup_distinctVars f)
  rw [← List.toFinset_card_of_nodup (distinct (reduce q)),← List.toFinset_card_of_nodup (distinct q.1)]
  apply Finset.card_le_card
  intro v used
  obtain ⟨outside,neg,pos⟩ := (Polarity.bipolar_iff (reduce q) q.2 v).mp (List.mem_toFinset.mp used)
  exact List.mem_toFinset.mpr ((Polarity.bipolar_iff q.1 q.2 v).mpr
    ⟨outside,transfer v false neg,transfer v true pos⟩)

theorem keys_count (q : Query) : (keys q).length ≤ q.1.length := by
  exact (List.dedup_sublist _).length_le.trans (by simp [ConflictComponents.potential])

theorem rows_reduce_le (q : Query) : (reduce q).length ≤ q.1.length := by
  let ps := promoted q
  let removed := q.1.filter (fun r => ps.contains (inner q.2 r))
  let kept := untouched q ps
  have unique : ps.Nodup := List.filter_sublist.nodup (List.nodup_dedup _)
  have inject : ps.toFinset ⊆ (removed.map (inner q.2)).toFinset := by
    intro k used
    have seen : k ∈ ps := List.mem_toFinset.mp used
    obtain ⟨r,hr,exact_⟩ := mem_keys.mp (List.mem_filter.mp seen).1
    have deleted : r ∈ removed := List.mem_filter.mpr ⟨hr,by rw [exact_]; exact List.contains_iff_mem.mpr seen⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,deleted,exact_⟩)
  have bound : ps.length ≤ removed.length := by
    rw [← List.toFinset_card_of_nodup unique]
    exact (Finset.card_le_card inject).trans (by simpa using List.toFinset_card_le (removed.map (inner q.2)))
  have full : q.1.length = removed.length + kept.length := by
    simpa [removed,kept,untouched,List.countP_eq_length_filter] using
      (List.length_eq_countP_add_countP (l := q.1) (fun r => ps.contains (inner q.2 r)))
  change (ps ++ kept).length ≤ q.1.length
  rw [List.length_append,full]
  exact Nat.add_le_add_right bound _

end CanonicalResidual.PinSummary.ExteriorScope.GuardGroups
