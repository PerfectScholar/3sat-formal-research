import ResidualNAEGuardClosureResolution

namespace CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure.Resolution

open Cslib.Logic.PL
open BoundedInputResolution (join opposite resolve)

set_option maxHeartbeats 1600000

private theorem join_in_alphabet {letters r s : Clause Nat} {pivot : Literal Nat}
    (useR : r ⊆ letters) (useS : s ⊆ letters) : join r s pivot ⊆ letters := by
  intro l hl
  rcases List.mem_append.mp hl with inR | inS
  · exact useR (List.mem_filter.mp inR).1
  · exact useS (List.mem_filter.mp inS).1

theorem ordinary_closure_covered {base source : CNF Nat}
    (initial : ∀ r ∈ source,Covered base r) :
    ∀ r ∈ ThreeLiteralClosure.closure source,Covered base r := by
  let p := ThreeLiteralClosure.frame source
  let start := ThreeLiteralClosure.keep p source
  have inside (k : Nat) : (ThreeLiteralClosure.step p)^[k] start ⊆ p.2 := by
    cases k with
    | zero => exact List.filter_sublist.subset
    | succ k =>
      rw [Function.iterate_succ_apply']
      exact (ThreeLiteralClosure.step_sublist ..).subset
  have trace (k : Nat) : ∀ r ∈ (ThreeLiteralClosure.step p)^[k] start,Covered base r := by
    induction k with
    | zero =>
      intro r hr
      obtain ⟨_,orig,ho,rfl⟩ := ThreeLiteralClosure.keep_membership.mp hr
      exact covered_mono (initial _ ho) (fun _ h =>
        ThreeLiteralClosure.in_ordered.mpr ⟨ThreeLiteralClosure.alphabet_contains ho h,h⟩)
    | succ k ih =>
      let live := (ThreeLiteralClosure.step p)^[k] start
      intro r hr
      rw [Function.iterate_succ_apply'] at hr
      obtain ⟨listed,raw,how,rfl⟩ := ThreeLiteralClosure.keep_membership.mp hr
      change raw ∈ live ++ live.flatMap (fun c => live.flatMap (resolve c)) at how
      rcases List.mem_append.mp how with old | fresh
      · apply covered_mono (ih _ old)
        intro l hl
        exact ThreeLiteralClosure.in_ordered.mpr ⟨ThreeLiteralClosure.catalog_scope (inside k old) hl,hl⟩
      · obtain ⟨c,hc,rest⟩ := List.mem_flatMap.mp fresh
        obtain ⟨d,hd,pos⟩ := List.mem_flatMap.mp rest
        obtain ⟨l,used,rfl⟩ := List.mem_map.mp pos
        have symbols := join_in_alphabet (ThreeLiteralClosure.catalog_scope (inside k hc))
          (ThreeLiteralClosure.catalog_scope (inside k hd)) (pivot := l)
        have bounded := ThreeLiteralClosure.catalog_wide_bound (List.nodup_dedup _) listed
        exact covered_resolve (p := l) (ih c hc) (ih d hd)
          (fun _ h => ThreeLiteralClosure.in_ordered.mpr ⟨symbols h,h⟩) bounded
  exact trace _

theorem augmented_width_three_covered {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ ThreeLiteralClosure.closure (augment f),Covered f r := by
  apply ordinary_closure_covered
  intro r hr
  rcases List.mem_append.mp hr with old | fresh
  · exact covered_input old (width r old)
  · exact closure_covered width r fresh

theorem covered_empty_iff (f : CNF Nat) : Covered f [] ↔ [] ∈ ThreeLiteralClosure.closure f := by
  constructor
  · rintro (⟨l,empty,_⟩ | ⟨r,hr,inside⟩)
    · exact (List.not_mem_nil empty).elim
    · obtain rfl : r = [] := List.eq_nil_iff_forall_not_mem.mpr (fun _ used => List.not_mem_nil (inside used))
      exact hr
  · exact fun h => .inr ⟨[],h,List.Subset.refl _⟩

theorem augment_cannot_add_width_three_refutation {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (empty : [] ∈ ThreeLiteralClosure.closure (augment f)) :
    [] ∈ ThreeLiteralClosure.closure f :=
  (covered_empty_iff f).mp (augmented_width_three_covered width _ empty)

theorem augment_width_three_refutation_iff {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    [] ∈ ThreeLiteralClosure.closure (augment f) ↔ [] ∈ ThreeLiteralClosure.closure f := by
  refine ⟨augment_cannot_add_width_three_refutation width,?_⟩
  intro old
  have originals (r : Clause Nat) (used : r ∈ f) : Covered (augment f) r :=
    covered_input (List.mem_append_left _ used) (width r used)
  exact (covered_empty_iff (augment f)).mp (ordinary_closure_covered originals [] old)

end CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure.Resolution
