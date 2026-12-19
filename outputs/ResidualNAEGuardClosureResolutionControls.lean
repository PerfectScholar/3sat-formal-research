import ResidualNAEGuardClosureResolutionBoundary
import ResidualPhaseRelativeBorderClauseRefutationUniformHardness

namespace CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure.Resolution

open Cslib.Logic.PL
open BoundedInputResolution (join resolve)

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

private theorem mate {b : Bank} {r : Clause Nat} (used : r ∈ materialize b) :
    r.map NAEMotif.neg ∈ materialize b := by
  obtain ⟨e,he,located⟩ := List.mem_flatMap.mp used
  apply List.mem_flatMap.mpr
  refine ⟨e,he,?_⟩
  simp only [emit,NAEMotif.nae,List.mem_cons,List.not_mem_nil,or_false] at located
  rcases located with rfl | rfl
  · simp [emit,NAEMotif.nae]
  · simp [emit,NAEMotif.nae,NAEMotif.neg]

theorem no_subclause_with_complement_falsifier {f : CNF Nat} {r : Clause Nat} {a : Nat → Bool}
    (model : f.eval a = true) (forbidden : Clause.eval a (r.map NAEMotif.neg) = false) :
    ¬ ∃ c ∈ materialize (closure f),c ⊆ r := by
  rintro ⟨c,hc,part⟩
  have holds := (CNF.eval_eq_true_iff ..).mp (closure_entails model) _ (mate hc)
  obtain ⟨l,hl,lit⟩ := (Clause.eval_eq_true_iff ..).mp holds
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
  have contrad := (Clause.eval_eq_true_iff ..).mpr
    ⟨NAEMotif.neg m,List.mem_map_of_mem (part hm),lit⟩
  rw [forbidden] at contrad
  contradiction

theorem stays_at_original_width_three {f : CNF Nat}
    (large : ∀ c ∈ f.map (ThreeLiteralClosure.ordered (ThreeLiteralClosure.alphabet f)),
      ∀ d ∈ f.map (ThreeLiteralClosure.ordered (ThreeLiteralClosure.alphabet f)),
      ∀ r ∈ resolve c d,3 < (ThreeLiteralClosure.ordered (ThreeLiteralClosure.alphabet f) r).length) :
    ThreeLiteralClosure.closure f = (ThreeLiteralClosure.frame f).2.filter
      (f.map (ThreeLiteralClosure.ordered (ThreeLiteralClosure.alphabet f))).contains := by
  let p := ThreeLiteralClosure.frame f
  let start := ThreeLiteralClosure.keep p f
  have canon : start ⊆ p.2 := List.filter_sublist.subset
  have generated : start ⊆ f.map (ThreeLiteralClosure.ordered (ThreeLiteralClosure.alphabet f)) := by
    intro r used
    obtain ⟨_,raw,orig,rfl⟩ := ThreeLiteralClosure.keep_membership.mp used
    exact List.mem_map_of_mem orig
  have boundary : ThreeLiteralClosure.step p start ⊆ start := by
    intro r used
    obtain ⟨listed,raw,how,rfl⟩ := ThreeLiteralClosure.keep_membership.mp used
    change raw ∈ start ++ start.flatMap (fun c => start.flatMap (resolve c)) at how
    rcases List.mem_append.mp how with old | added
    · have canonical : ThreeLiteralClosure.ordered p.1 raw = raw :=
        ThreeLiteralClosure.catalog_fixed (letters := ThreeLiteralClosure.alphabet f) (canon old)
      rwa [canonical]
    · obtain ⟨c,cOld,hc⟩ := List.mem_flatMap.mp added
      obtain ⟨d,dOld,comes⟩ := List.mem_flatMap.mp hc
      have big := large c (generated cOld) d (generated dOld) raw comes
      have small := ThreeLiteralClosure.catalog_wide_bound (List.nodup_dedup _) listed
      change 3 < (ThreeLiteralClosure.ordered p.1 raw).length at big
      omega
  have stable : ThreeLiteralClosure.step p start = start := by
    have survives := ThreeLiteralClosure.step_increases canon
    change (p.2.filter ((BoundedInputResolution.learn start 1).map (ThreeLiteralClosure.ordered p.1)).contains) =
      (p.2.filter (f.map (ThreeLiteralClosure.ordered p.1)).contains)
    apply List.filter_congr
    intro c hc
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => (List.mem_filter.mp (boundary (List.mem_filter.mpr ⟨hc,h⟩))).2,
      fun h => (List.mem_filter.mp (survives (List.mem_filter.mpr ⟨hc,h⟩))).2⟩
  change (ThreeLiteralClosure.step p)^[p.2.length] start = start
  exact Function.iterate_fixed stable _

namespace Controls

set_option maxRecDepth 5500

def asymmetric : CNF Nat := [[(0,true),(1,true),(3,true)],[(3,false),(2,true)]]

def target : Clause Nat := [(0,true),(1,true),(2,true)]

theorem ordinary_derives_target :
    ThreeLiteralClosure.ordered (ThreeLiteralClosure.alphabet asymmetric) target ∈
      ThreeLiteralClosure.closure asymmetric := by
  let l : Clause Nat := [(0,true),(1,true),(3,true)]
  let r : Clause Nat := [(3,false),(2,true)]
  let letters := ThreeLiteralClosure.alphabet asymmetric
  have left : ThreeLiteralClosure.ordered letters l ∈ ThreeLiteralClosure.closure asymmetric :=
    ThreeLiteralClosure.original_in_closure (by simp [asymmetric,l]) (by decide)
  have right : ThreeLiteralClosure.ordered letters r ∈ ThreeLiteralClosure.closure asymmetric :=
    ThreeLiteralClosure.original_in_closure (by simp [asymmetric,r]) (by decide)
  have result := ThreeLiteralClosure.closure_has_join left right
    (l := (3,true)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (show ThreeLiteralClosure.ordered letters
    (join (ThreeLiteralClosure.ordered letters l) (ThreeLiteralClosure.ordered letters r) (3,true)) =
      ThreeLiteralClosure.ordered letters target by decide +kernel) ▸ result

theorem directional_misses_target :
    ¬ ∃ r ∈ materialize (closure asymmetric),r ⊆ target :=
  no_subclause_with_complement_falsifier (a := fun _ => true) (by decide +kernel) (by decide +kernel)

open CanonicalResidual.NAE (fano)

private def normFano := fano.map (ThreeLiteralClosure.ordered (ThreeLiteralClosure.alphabet fano))

theorem fano_width : ∀ r ∈ fano,r.length ≤ 3 := by
  have checked : fano.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp checked r hr)

private theorem fano_large_joins :
    ∀ c ∈ normFano,∀ d ∈ normFano,∀ r ∈ resolve c d,
      3 < (ThreeLiteralClosure.ordered (ThreeLiteralClosure.alphabet fano) r).length := by
  have checked : normFano.all (fun c => normFano.all (fun d =>
      (resolve c d).all (fun r => decide (3 < (ThreeLiteralClosure.ordered
        (ThreeLiteralClosure.alphabet fano) r).length)))) = true := by
    decide +kernel
  intro c hc d hd r hr
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked c hc) d hd) r hr)

theorem fano_no_width_three_refutation : [] ∉ ThreeLiteralClosure.closure fano := by
  rw [stays_at_original_width_three fano_large_joins]
  intro h
  have noEmpty : ([] : Clause Nat) ∉ normFano := by decide +kernel
  exact noEmpty (List.contains_iff_mem.mp (List.mem_filter.mp h).2)

theorem augmented_fano_barrier : ¬ (augment fano).Satisfiable ∧
    [] ∉ ThreeLiteralClosure.closure (augment fano) := by
  refine ⟨?_,fun h => fano_no_width_three_refutation (augment_cannot_add_width_three_refutation fano_width h)⟩
  rintro ⟨a,h⟩
  exact ProjectionWidth.RelativeBorder.ClauseRefutation.fano_unsatisfiable ⟨a,(augment_eval fano a).symm.trans h⟩

end Controls
end CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure.Resolution
