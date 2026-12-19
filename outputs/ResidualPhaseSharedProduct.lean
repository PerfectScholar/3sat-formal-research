import ResidualPhaseMixedWidth

namespace CanonicalResidual.ProjectionWidth.SharedProduct

open Cslib.Logic.PL
open Unate (Phases names model clause_failed)

/-- The first field is binary context, followed by ternary clauses and long clauses. -/
abbrev Prepared := CNF Nat × (CNF Nat × CNF Nat)

def shared (q : Phases) : CNF Nat := q.1.filter q.2.contains

def separate (q : Phases) : Phases :=
  (q.1.filter (fun r => !q.2.contains r),q.2.filter (fun r => !q.1.contains r))

def products (q : Phases) : CNF Nat :=
  q.1.flatMap fun r => q.2.map fun s => (r ++ s).dedup

def partition (c ps : CNF Nat) : Prepared :=
  (c ++ ps.filter (fun r => decide (r.length ≤ 2)),
    ps.filter (fun r => r.length == 3),ps.filter (fun r => decide (3 < r.length)))

def prepare (q : Phases) : Prepared := partition (shared q) (products (separate q))

def short (d : Prepared) : CNF Nat := d.1 ++ d.2.1

theorem in_shared {q : Phases} {r : Clause Nat} :
    r ∈ shared q ↔ r ∈ q.1 ∧ r ∈ q.2 := by
  simp only [shared,List.mem_filter,List.contains_iff_mem]

theorem in_separate_left {q : Phases} {r : Clause Nat} :
    r ∈ (separate q).1 ↔ r ∈ q.1 ∧ r ∉ q.2 := by
  simp [separate]

theorem in_separate_right {q : Phases} {r : Clause Nat} :
    r ∈ (separate q).2 ↔ r ∈ q.2 ∧ r ∉ q.1 := by
  simp [separate]

theorem in_products {q : Phases} {t : Clause Nat} :
    t ∈ products q ↔ ∃ r ∈ q.1, ∃ s ∈ q.2, (r ++ s).dedup = t := by
  simp only [products,List.mem_flatMap,List.mem_map]

theorem products_count (q : Phases) : (products q).length = q.1.length * q.2.length := by
  unfold products
  induction q.1 with
  | nil => simp
  | cons r rs ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem product_eval (r s : Clause Nat) (a : Nat → Bool) :
    Clause.eval a (r ++ s).dedup = (r.eval a || s.eval a) := by
  rw [Bool.eq_iff_iff,Clause.eval_eq_true_iff,Bool.or_eq_true,
    Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  simp only [List.mem_dedup,List.mem_append]
  constructor
  · rintro ⟨l,h,ok⟩
    exact h.elim (fun hl => .inl ⟨l,hl,ok⟩) (fun hl => .inr ⟨l,hl,ok⟩)
  · rintro (⟨l,hl,ok⟩ | ⟨l,hl,ok⟩)
    · exact ⟨l,.inl hl,ok⟩
    · exact ⟨l,.inr hl,ok⟩

theorem factor_eval (q : Phases) (a : Nat → Bool) :
    (shared q ++ products (separate q)).eval a = true ↔ model q a := by
  rw [CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨context,pairs⟩
    by_contra bad
    have missed (f : CNF Nat) (hm : f.eval a ≠ true) : ∃ r ∈ f, r.eval a = false := by
      by_contra! none
      exact hm ((CNF.eval_eq_true_iff ..).mpr (fun r hr => Bool.eq_true_of_not_eq_false (none r hr)))
    obtain ⟨r,hr,rbad⟩ := missed q.1 (fun h => bad (.inl h))
    obtain ⟨s,hs,sbad⟩ := missed q.2 (fun h => bad (.inr h))
    have left : r ∉ q.2 := fun both => Bool.false_ne_true
      (rbad.symm.trans ((CNF.eval_eq_true_iff ..).mp context r (in_shared.mpr ⟨hr,both⟩)))
    have right : s ∉ q.1 := fun both => Bool.false_ne_true
      (sbad.symm.trans ((CNF.eval_eq_true_iff ..).mp context s (in_shared.mpr ⟨both,hs⟩)))
    have hit := (CNF.eval_eq_true_iff ..).mp pairs _ (in_products.mpr
      ⟨r,in_separate_left.mpr ⟨hr,left⟩,s,in_separate_right.mpr ⟨hs,right⟩,rfl⟩)
    simp [product_eval,rbad,sbad] at hit
  · intro m
    constructor
    · exact (CNF.eval_eq_true_iff ..).mpr (fun r hr =>
        m.elim (fun h => (CNF.eval_eq_true_iff ..).mp h r (in_shared.mp hr).1)
          (fun h => (CNF.eval_eq_true_iff ..).mp h r (in_shared.mp hr).2))
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro t ht
      obtain ⟨r,hr,s,hs,rfl⟩ := in_products.mp ht
      rw [product_eval,Bool.or_eq_true]
      exact m.elim (fun h => .inl ((CNF.eval_eq_true_iff ..).mp h r (in_separate_left.mp hr).1))
        (fun h => .inr ((CNF.eval_eq_true_iff ..).mp h s (in_separate_right.mp hs).1))

private theorem partition_short {c ps : CNF Nat} {r : Clause Nat} :
    r ∈ short (partition c ps) ↔ r ∈ c ∨ r ∈ ps ∧ r.length ≤ 3 := by
  simp only [short,partition,List.mem_append,List.mem_filter,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ((hc | ⟨hp,le⟩) | ⟨hp,eq⟩)
    · exact .inl hc
    · exact .inr ⟨hp,by omega⟩
    · exact .inr ⟨hp,by omega⟩
  · rintro (hc | ⟨hp,le⟩)
    · exact .inl (.inl hc)
    · by_cases small : r.length ≤ 2
      · exact .inl (.inr ⟨hp,small⟩)
      · exact .inr ⟨hp,by omega⟩

theorem prepare_eval {p : Phases} (h : Implicate.Binary p) (a : Nat → Bool) :
    model p a ↔
      (short (prepare (Implicate.pair p))).eval a = true ∧
      (prepare (Implicate.pair p)).2.2.eval a = true := by
  let q := Implicate.pair p
  change model p a ↔ (short (prepare q)).eval a = true ∧ (prepare q).2.2.eval a = true
  have eq : model p a ↔ model q a := by
    simp only [model,q,(Implicate.pair_eval h a).1,(Implicate.pair_eval h a).2]
  rw [eq,← factor_eval q a,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro all
    refine ⟨fun r hr => ?_,fun r hr => all r (List.mem_append_right _ (List.mem_filter.mp hr).1)⟩
    exact all r ((partition_short.mp hr).elim (List.mem_append_left _) (fun h => List.mem_append_right _ h.1))
  · rintro ⟨small,large⟩ r hr
    rcases List.mem_append.mp hr with hc | hp
    · exact small r (partition_short.mpr (.inl hc))
    · by_cases size : r.length ≤ 3
      · exact small r (partition_short.mpr (.inr ⟨hp,size⟩))
      · exact large r (List.mem_filter.mpr ⟨hp,decide_eq_true (Nat.lt_of_not_ge size)⟩)

theorem context_binary {p : Phases} (h : Implicate.Binary p) :
    ∀ r ∈ (prepare (Implicate.pair p)).1, r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with hc | hp
  · exact (Implicate.pair_width h false r (in_shared.mp hc).1).1
  · exact of_decide_eq_true (List.mem_filter.mp hp).2

theorem short_width {p : Phases} (h : Implicate.Binary p) :
    ∀ r ∈ short (prepare (Implicate.pair p)), r.length ≤ 3 := by
  intro r hr
  rcases partition_short.mp hr with hc | hp
  · exact (Implicate.pair_width h false r (in_shared.mp hc).1).1.trans (by decide)
  · exact hp.2

theorem short_scope {p : Phases} (h : Implicate.Binary p) :
    (short (prepare (Implicate.pair p))).vars ⊆ names p := by
  intro v hv
  obtain ⟨t,ht,b,used⟩ := CNF.mem_vars.mp hv
  apply (Implicate.mem_alphabet (l := (v,b))).mp
  rcases partition_short.mp ht with common | ⟨hp,_⟩
  · exact (Implicate.pair_width h false t (in_shared.mp common).1).2.2 used
  · obtain ⟨r,hr,s,hs,rfl⟩ := in_products.mp hp
    exact (List.mem_append.mp (List.mem_dedup.mp used)).elim
      ((Implicate.pair_width h false r (in_separate_left.mp hr).1).2.2 ·)
      ((Implicate.pair_width h true s (in_separate_right.mp hs).1).2.2 ·)

theorem short_covers {p : Phases} (h : Implicate.Binary p) (a : Nat → Bool) :
    (short (prepare (Implicate.pair p))).eval a = true ↔ Covered 3 (names p) (model p) a := by
  rw [Implicate.covered_iff h,CNF.eval_eq_true_iff]
  constructor
  · intro all r hr s hs noR noS
    have privateR : r ∉ (Implicate.pair p).2 := fun both =>
      Bool.false_ne_true (noR.symm.trans (all r (partition_short.mpr (.inl (in_shared.mpr ⟨hr,both⟩)))))
    have privateS : s ∉ (Implicate.pair p).1 := fun both =>
      Bool.false_ne_true (noS.symm.trans (all s (partition_short.mpr (.inl (in_shared.mpr ⟨both,hs⟩)))))
    by_contra! small
    have used := in_products.mpr ⟨r,in_separate_left.mpr ⟨hr,privateR⟩,
      s,in_separate_right.mpr ⟨hs,privateS⟩,rfl⟩
    have passed := all _ (partition_short.mpr (.inr ⟨used,small⟩))
    simp [product_eval,noR,noS] at passed
  · intro all t ht
    apply Bool.eq_true_of_not_eq_false
    intro bad
    rcases partition_short.mp ht with common | ⟨used,len⟩
    · have both := in_shared.mp common
      have big := all t both.1 t both.2 bad bad
      have len : (t ++ t).dedup.length ≤ 2 :=
        (List.nodup_dedup _).length_le_of_subset
          (fun _ hit => (List.mem_append.mp (List.mem_dedup.mp hit)).elim id id)
        |>.trans (Implicate.pair_width h false t both.1).1
      omega
    · obtain ⟨r,hr,s,hs,rfl⟩ := in_products.mp used
      rw [product_eval,Bool.or_eq_false_iff] at bad
      have big := all r (in_separate_left.mp hr).1 s (in_separate_right.mp hs).1 bad.1 bad.2
      omega

theorem width_iff_long_entailed {p : Phases} (h : Implicate.Binary p) :
    Unate.WidthThree p ↔
      ∀ r ∈ (prepare (Implicate.pair p)).2.2, ∀ a,
        (short (prepare (Implicate.pair p))).eval a = true → r.eval a = true := by
  rw [Unate.WidthThree,representable_iff]
  constructor
  · intro closed r hr a sml
    have m := closed a ((short_covers h a).mp sml)
    exact (CNF.eval_eq_true_iff ..).mp ((prepare_eval h a).mp m).2 r hr
  · intro ent a cover
    have sml := (short_covers h a).mpr cover
    exact (prepare_eval h a).mpr ⟨sml,(CNF.eval_eq_true_iff ..).mpr (fun r hr => ent r hr a sml)⟩

end CanonicalResidual.ProjectionWidth.SharedProduct

#print axioms CanonicalResidual.ProjectionWidth.SharedProduct.products_count
#print axioms CanonicalResidual.ProjectionWidth.SharedProduct.prepare_eval
#print axioms CanonicalResidual.ProjectionWidth.SharedProduct.width_iff_long_entailed
