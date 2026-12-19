import ResidualChoiceFrontierMajority

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority

open SemanticScope (overwrite bucket outside mem_bucket mem_outside)
open LocalWitness (Triple picked triples mem_triples)
open BlockSummary (agrees)

def BinaryClosed (ts : Network) : Prop :=
  ∀ t ∈ ts,t.1.length ≤ 2 ∧ TableClosed t

def BinaryClosedBy (op : Operations) (ts : Network) : Prop :=
  ∀ t ∈ ts,t.1.length ≤ 2 ∧ TableClosedBy op t

theorem holds_closed_by {op : Operations} {ts : Network} (preserve : ∀ t ∈ ts,TableClosedBy op t) :
    ClosedBy op (Holds ts) := by
  intro a b c ha hb hc t ht
  exact preserve t ht a b c (ha t ht) (hb t ht) (hc t ht)

def prep (ts : Network) : Network := (ts.flatMap pairs).dedup

theorem prep_shape_by {op : Operations} {ts : Network} (closed : ∀ t ∈ ts,TableClosedBy op t) : BinaryClosedBy op (prep ts) := by
  intro t ht
  obtain ⟨s,hs,present⟩ := List.mem_flatMap.mp (List.mem_dedup.mp ht)
  exact ⟨(pair_properties present).2.1,pairs_closed_by (closed s hs) present⟩

theorem prep_shape {ts : Network} (closed : ∀ t ∈ ts,TableClosed t) : BinaryClosed (prep ts) :=
  prep_shape_by (op := fixedOperations) closed

theorem prep_exact_by {op : Operations} {ts : Network} (closed : ∀ t ∈ ts,TableClosedBy op t) (a : Assignment) :
    Holds (prep ts) a ↔ Holds ts a := by
  constructor
  · intro all t ht
    exact (pairs_exact_by (closed t ht) a).mp
      (fun u hu => all u (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t,ht,hu⟩)))
  · intro all t ht
    obtain ⟨s,hs,present⟩ := List.mem_flatMap.mp (List.mem_dedup.mp ht)
    exact (pairs_exact_by (closed s hs) a).mpr (all s hs) t present

theorem prep_exact {ts : Network} (closed : ∀ t ∈ ts,TableClosed t) (a : Assignment) :
    Holds (prep ts) a ↔ Holds ts a :=
  prep_exact_by (op := fixedOperations) closed a

private theorem picked_incident {ts : Network} {v : Nat} {q : Triple}
    (listed : q ∈ triples (bucket ts v)) : picked q ⊆ bucket ts v := by
  intro t ht
  obtain ⟨a,b,c⟩ := mem_triples.mp listed
  simp only [picked,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl <;> assumption

private theorem picked_bucket {ts : Network} {v : Nat} {q : Triple} (listed : q ∈ triples (bucket ts v)) :
    bucket (picked q) v = picked q := by
  apply List.filter_eq_self.mpr
  intro t ht
  exact List.contains_iff_mem.mpr (mem_bucket.mp (picked_incident listed ht)).2

private theorem picked_fits {ts : Network} {v : Nat} {q : Triple}
    (rank : ∀ t ∈ ts,t.1.length ≤ 2) (listed : q ∈ triples (bucket ts v)) :
    v ∈ names (bucket (picked q) v) ∧ (names (bucket (picked q) v)).length ≤ 4 := by
  rw [picked_bucket listed]
  have live : v ∈ names (picked q) :=
    mem_names.mpr ⟨q.1,List.mem_cons_self,(mem_bucket.mp (mem_triples.mp listed).1).2⟩
  have near : (LocalWitness.visible v q).length ≤ 3 :=
    LocalWitness.visible_of_rank (r := 1) rank listed
  have sub : names (picked q) ⊆ v::LocalWitness.visible v q := by
    intro u hu
    by_cases is : u = v
    · exact List.mem_cons.mpr (.inl is)
    · exact List.mem_cons.mpr (.inr (LocalWitness.mem_visible.mpr ⟨hu,is⟩))
  have count : (names (picked q)).length ≤ (v::LocalWitness.visible v q).length :=
    (List.nodup_dedup _).length_le_of_subset sub
  exact ⟨live,by simp only [List.length_cons] at count; omega⟩

def projected (v : Nat) (q : Triple) : Table := SemanticScope.emit 4 (picked q) v

theorem projected_closed_by {op : Operations} {ts : Network} {v : Nat} {q : Triple}
    (base : BinaryClosedBy op ts) (listed : q ∈ triples (bucket ts v)) : TableClosedBy op (projected v q) := by
  have ⟨live,small⟩ := picked_fits (fun t ht => (base t ht).1) listed
  have models : ClosedBy op (Holds (bucket (picked q) v)) := holds_closed_by (fun t ht =>
    (base t (mem_bucket.mp (picked_incident listed (mem_bucket.mp ht).1)).1).2)
  intro a b c ha hb hc
  obtain ⟨x,fitX,okX⟩ := (SemanticScope.emit_exact live small a).mp ha
  obtain ⟨y,fitY,okY⟩ := (SemanticScope.emit_exact live small b).mp hb
  obtain ⟨z,fitZ,okZ⟩ := (SemanticScope.emit_exact live small c).mp hc
  refine (SemanticScope.emit_exact live small (combineBy op a b c)).mpr
    ⟨combineBy op x y z,fun u hu => ?_,models x y z okX okY okZ⟩
  simp [combineBy,fitX u hu,fitY u hu,fitZ u hu]

theorem projected_closed {ts : Network} {v : Nat} {q : Triple}
    (base : BinaryClosed ts) (listed : q ∈ triples (bucket ts v)) : TableClosed (projected v q) :=
  projected_closed_by (op := fixedOperations) base listed

theorem projected_exact_of_rank {ts : Network} {v : Nat} {q : Triple}
    (rank : ∀ t ∈ ts,t.1.length ≤ 2) (listed : q ∈ triples (bucket ts v)) (a : Assignment) :
    eval (projected v q) a = true ↔ ∃ x : Value,Holds (picked q) (overwrite a v x) := by
  have ⟨live,small⟩ := picked_fits rank listed
  change eval (SemanticScope.emit 4 (picked q) v) a = true ↔ _
  rw [SemanticScope.emit_exact live small]
  constructor
  · rintro ⟨x,same,good⟩
    refine ⟨x v,?_⟩
    intro t ht
    have selected : t ∈ bucket (picked q) v := (picked_bucket listed).symm ▸ ht
    have fixed (u : Nat) (hu : u ∈ t.1) : overwrite a v (x v) u = x u := by
      by_cases self : u = v
      · simp [overwrite,self]
      · have slot := SemanticScope.mem_neighbors.mpr ⟨mem_names.mpr ⟨t,selected,hu⟩,self⟩
        simpa [overwrite,self] using (same u slot).symm
    exact (eval_congr fixed).trans (good t selected)
  · rintro ⟨x,good⟩
    refine ⟨overwrite a v x,fun u hu => ?_,fun t ht => good t (mem_bucket.mp ht).1⟩
    simp [overwrite,(SemanticScope.mem_neighbors.mp hu).2]

theorem projected_exact {ts : Network} {v : Nat} {q : Triple}
    (base : BinaryClosed ts) (listed : q ∈ triples (bucket ts v)) (a : Assignment) :
    eval (projected v q) a = true ↔ ∃ x : Value,Holds (picked q) (overwrite a v x) :=
  projected_exact_of_rank (fun t ht => (base t ht).1) listed a

theorem all_projected_iff (ts : Network) (v : Nat) (a : Assignment) :
    (∀ q ∈ triples ts,∃ x : Value,Holds (picked q) (overwrite a v x)) ↔
      ∃ x : Value,Holds ts (overwrite a v x) := by
  constructor
  · intro checked
    apply (LocalWitness.all_tests_iff v ts a).mp
    intro q hq
    obtain ⟨x,good⟩ := checked q hq
    cases x with
    | none => simp [LocalWitness.test,good q.1 List.mem_cons_self]
    | some b =>
      cases b
      · simp [LocalWitness.test,good q.2.1 (by simp [picked])]
      · simp [LocalWitness.test,good q.2.2 (by simp [picked])]
  · rintro ⟨x,good⟩ q hq
    refine ⟨x,?_⟩
    intro t ht
    obtain ⟨l,m,r⟩ := mem_triples.mp hq
    simp only [picked,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact good _ l
    · exact good _ m
    · exact good _ r

def emitted (ts : Network) (v : Nat) : Network :=
  (triples (bucket ts v)).flatMap fun q => pairs (projected v q)

def eliminate (ts : Network) (v : Nat) : Network := (emitted ts v ++ outside ts v).dedup

theorem eliminate_shape_by {op : Operations} {ts : Network} {v : Nat} (base : BinaryClosedBy op ts) : BinaryClosedBy op (eliminate ts v) := by
  intro t ht
  rcases List.mem_append.mp (List.mem_dedup.mp ht) with made | old
  · obtain ⟨q,hq,part⟩ := List.mem_flatMap.mp made
    exact ⟨(pair_properties part).2.1,pairs_closed_by (projected_closed_by base hq) part⟩
  · exact base t (mem_outside.mp old).1

theorem eliminate_shape {ts : Network} {v : Nat} (base : BinaryClosed ts) : BinaryClosed (eliminate ts v) :=
  eliminate_shape_by (op := fixedOperations) base

theorem emitted_exact_by {op : Operations} {ts : Network} {v : Nat} (base : BinaryClosedBy op ts) (a : Assignment) :
    Holds (emitted ts v) a ↔ ∃ x : Value,Holds (bucket ts v) (overwrite a v x) := by
  rw [← all_projected_iff]
  constructor
  · intro all q hq
    exact (projected_exact_of_rank (fun t ht => (base t ht).1) hq a).mp ((pairs_exact_by (projected_closed_by base hq) a).mp
      (fun t ht => all t (List.mem_flatMap.mpr ⟨q,hq,ht⟩)))
  · intro all t ht
    obtain ⟨q,hq,part⟩ := List.mem_flatMap.mp ht
    exact ((pairs_exact_by (projected_closed_by base hq) a).mpr
      ((projected_exact_of_rank (fun t ht => (base t ht).1) hq a).mpr (all q hq))) t part

theorem emitted_exact {ts : Network} {v : Nat} (base : BinaryClosed ts) (a : Assignment) :
    Holds (emitted ts v) a ↔ ∃ x : Value,Holds (bucket ts v) (overwrite a v x) :=
  emitted_exact_by (op := fixedOperations) base a

theorem eliminate_exact_by {op : Operations} {ts : Network} {v : Nat} (base : BinaryClosedBy op ts) :
    Sat (eliminate ts v) ↔ Sat ts := by
  constructor
  · rintro ⟨a,good⟩
    obtain ⟨x,localGood⟩ := (emitted_exact_by base a).mp
      (fun t ht => good t (List.mem_dedup.mpr (List.mem_append_left _ ht)))
    refine ⟨overwrite a v x,?_⟩
    intro t ht
    by_cases involved : v ∈ t.1
    · exact localGood t (mem_bucket.mpr ⟨ht,involved⟩)
    · have before := good t (List.mem_dedup.mpr (List.mem_append_right _ (mem_outside.mpr ⟨ht,involved⟩)))
      exact (eval_congr (fun u hu => by
        have other : u ≠ v := fun eq => involved (eq ▸ hu)
        simp [overwrite,other])).trans before
  · rintro ⟨a,good⟩
    have same : overwrite a v (a v) = a := by
      funext u
      by_cases self : u = v <;> simp [overwrite,self]
    have localGood := (emitted_exact_by base a).mpr
      ⟨a v,fun t ht => same.symm ▸ good t (mem_bucket.mp ht).1⟩
    refine ⟨a,?_⟩
    intro t ht
    rcases List.mem_append.mp (List.mem_dedup.mp ht) with new | old
    · exact localGood t new
    · exact good t (mem_outside.mp old).1

theorem eliminate_exact {ts : Network} {v : Nat} (base : BinaryClosed ts) :
    Sat (eliminate ts v) ↔ Sat ts :=
  eliminate_exact_by (op := fixedOperations) base

theorem projected_names {ts : Network} {v : Nat} {q : Triple}
    (listed : q ∈ triples (bucket ts v)) {u : Nat} (used : u ∈ (projected v q).1) :
    u ∈ names ts ∧ u ≠ v := by
  obtain ⟨seen,other⟩ := SemanticScope.mem_neighbors.mp (SemanticScope.emit_scope used)
  obtain ⟨t,ht,hu⟩ := mem_names.mp seen
  exact ⟨mem_names.mpr ⟨t,(mem_bucket.mp (picked_incident listed (mem_bucket.mp ht).1)).1,hu⟩,other⟩

theorem eliminate_names (ts : Network) (v : Nat) :
    names (eliminate ts v) ⊆ names ts ∧ v ∉ names (eliminate ts v) := by
  have each (u : Nat) (hu : u ∈ names (eliminate ts v)) : u ∈ names ts ∧ u ≠ v := by
    obtain ⟨t,ht,field⟩ := mem_names.mp hu
    rcases List.mem_append.mp (List.mem_dedup.mp ht) with made | old
    · obtain ⟨q,hq,part⟩ := List.mem_flatMap.mp made
      exact projected_names hq ((pair_properties part).1 field)
    · have fact := mem_outside.mp old
      exact ⟨mem_names.mpr ⟨t,fact.1,field⟩,fun eq => fact.2 (eq ▸ field)⟩
  exact ⟨fun _ h => (each _ h).1,fun h => (each _ h).2 rfl⟩

theorem eliminate_strict {ts : Network} {v : Nat} (used : v ∈ names ts) :
    (names (eliminate ts v)).length < (names ts).length := by
  have ⟨sub,gone⟩ := eliminate_names ts v
  have withPivot : v::names (eliminate ts v) ⊆ names ts := by
    intro u hu
    exact (List.mem_cons.mp hu).elim (fun eq => eq.symm ▸ used) (fun h => sub h)
  have size := (List.nodup_cons.mpr ⟨gone,List.nodup_dedup _⟩).length_le_of_subset withPivot
  simpa using size

def firstName (ts : Network) : Option Nat := (names ts).find? (fun _ => true)

def advance (ts : Network) : Network := (firstName ts).elim ts (eliminate ts)

theorem advance_shape_by {op : Operations} {ts : Network} (base : BinaryClosedBy op ts) : BinaryClosedBy op (advance ts) := by
  cases h : firstName ts with
  | none => simpa [advance,h] using base
  | some v => simpa [advance,h] using (eliminate_shape_by (v := v) base)

theorem advance_shape {ts : Network} (base : BinaryClosed ts) : BinaryClosed (advance ts) :=
  advance_shape_by (op := fixedOperations) base

theorem advance_exact_by {op : Operations} {ts : Network} (base : BinaryClosedBy op ts) : Sat (advance ts) ↔ Sat ts := by
  cases h : firstName ts with
  | none => simp [advance,h]
  | some v => simpa [advance,h] using (eliminate_exact_by (v := v) base)

theorem advance_exact {ts : Network} (base : BinaryClosed ts) : Sat (advance ts) ↔ Sat ts :=
  advance_exact_by (op := fixedOperations) base

def sweep (ts : Network) : Network := advance^[(names (prep ts)).length] (prep ts)

theorem sweep_closed (ts : Network) : names (sweep ts) = [] := by
  have finishes (n : Nat) (s : Network) (budget : (names s).length ≤ n) :
      names (advance^[n] s) = [] := by
    induction n generalizing s with
    | zero =>
      change names s = []
      exact List.length_eq_zero_iff.mp (by omega)
    | succ k ih =>
      cases h : firstName s with
      | none =>
        have fixed : advance s = s := by simp [advance,h]
        rw [Function.iterate_fixed fixed]
        by_contra nonempty
        obtain ⟨u,used⟩ := List.exists_mem_of_ne_nil (l := names s) nonempty
        exact (List.find?_eq_none.mp h u used rfl).elim
      | some v =>
        have used := List.mem_of_find?_eq_some h
        have smaller := eliminate_strict used
        rw [Function.iterate_succ_apply]
        exact ih _ (by simpa [advance,h] using (show (names (eliminate s v)).length ≤ k by omega))
  exact finishes _ _ le_rfl

theorem sweep_exact_by {op : Operations} {ts : Network} (closed : ∀ t ∈ ts,TableClosedBy op t) : Sat (sweep ts) ↔ Sat ts := by
  have many (k : Nat) : BinaryClosedBy op (advance^[k] (prep ts)) ∧ (Sat (advance^[k] (prep ts)) ↔ Sat ts) := by
    induction k with
    | zero =>
      refine ⟨prep_shape_by closed,?_⟩
      exact exists_congr (prep_exact_by closed)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨advance_shape_by ih.1,(advance_exact_by ih.1).trans ih.2⟩
  exact (many _).2

theorem sweep_exact {ts : Network} (closed : ∀ t ∈ ts,TableClosed t) : Sat (sweep ts) ↔ Sat ts :=
  sweep_exact_by (op := fixedOperations) closed

def decideMajority (ts : Network) : Option Bool :=
  if ts.all check then some (BlockSummary.check (sweep ts) [] []) else none

theorem decideMajority_total {ts : Network} :
    (∃ b,decideMajority ts = some b) ↔ ∀ t ∈ ts,TableClosed t := by
  have tested : ts.all check = true ↔ ∀ t ∈ ts,TableClosed t := by
    simp only [List.all_eq_true,check_iff]
  rw [← tested]
  by_cases fit : ts.all check = true
  · simp [decideMajority,fit]
  · simp [decideMajority,fit]

theorem finish_exact_by {op : Operations} {ts : Network} (closed : ∀ t ∈ ts,TableClosedBy op t) :
    BlockSummary.check (sweep ts) [] [] = true ↔ Sat ts := by
  have independent (t : Table) (ht : t ∈ sweep ts) (a : Assignment) :
      eval t (read [] []) = eval t a := eval_congr (fun u hu =>
    (List.not_mem_nil (sweep_closed ts ▸ mem_names.mpr ⟨t,ht,hu⟩)).elim)
  have final : Holds (sweep ts) (read [] []) ↔ Sat (sweep ts) := by
    constructor
    · exact fun h => ⟨read [] [],h⟩
    · rintro ⟨a,h⟩ t ht
      exact (independent t ht a).trans (h t ht)
  exact (BlockSummary.check_iff.trans final).trans (sweep_exact_by closed)

theorem decideMajority_exact {ts : Network} {b : Bool} (hit : decideMajority ts = some b) :
    b = true ↔ Sat ts := by
  have closed := decideMajority_total.mp ⟨b,hit⟩
  have ready : ts.all check = true :=
    List.all_eq_true.mpr (fun t ht => (check_iff t).mpr (closed t ht))
  have shape : BlockSummary.check (sweep ts) [] [] = b := by simpa [decideMajority,ready] using hit
  rw [← shape]
  exact finish_exact_by (op := fixedOperations) closed

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority
