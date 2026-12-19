import ResidualThreeLiteralFeedback
import ResidualSignedAffineFeedbackDistinct
import ResidualScopeGuardStarLinearNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.ShortResolution.LinearBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open DistinctSupports (support_mem DistinctThree)
open ThreeLiteralClosure (alphabet ordered)
open BoundedInputResolution (join opposite learn)
open HornPair (LinearThree)

set_option maxHeartbeats 1150000

private abbrev Cl := Cslib.Logic.PL.Clause Nat

theorem ordered_support {r letters : Cl} (included : r ⊆ letters) :
    DistinctSupports.support (ordered letters r) = DistinctSupports.support r := by
  ext v
  simp only [support_mem]
  exact ⟨fun ⟨l,used,eq⟩ => ⟨l,(ThreeLiteralClosure.in_ordered.mp used).2,eq⟩,
    fun ⟨l,used,eq⟩ => ⟨l,ThreeLiteralClosure.in_ordered.mpr ⟨included used,used⟩,eq⟩⟩

theorem seed_linear {f : CNF Nat} (shape : LinearThree f) : LinearThree (ThreeLiteralClosure.keep (ThreeLiteralClosure.frame f) f) := by
  constructor
  · intro r used
    obtain ⟨present,raw,source,rfl⟩ := ThreeLiteralClosure.keep_membership.mp used
    have card : (DistinctSupports.support (ordered (alphabet f) raw)).card = 3 :=
      (congrArg Finset.card (ordered_support (ThreeLiteralClosure.alphabet_contains source))).trans
        (shape.1 raw source).2
    have cap := ThreeLiteralClosure.catalog_wide_bound (List.nodup_dedup _) present
    have least := List.toFinset_card_le ((ordered (alphabet f) raw).map Prod.fst)
    change (DistinctSupports.support (ordered (alphabet f) raw)).card ≤ _ at least
    rw [List.length_map,card] at least
    exact ⟨Nat.le_antisymm cap least,card⟩
  · intro r hr s hs different
    obtain ⟨_,raw,used,rfl⟩ := ThreeLiteralClosure.keep_membership.mp hr
    obtain ⟨_,other,present,rfl⟩ := ThreeLiteralClosure.keep_membership.mp hs
    change ((DistinctSupports.support (ordered (alphabet f) raw)) ∩
      (DistinctSupports.support (ordered (alphabet f) other))).card ≤ 1
    rw [ordered_support (ThreeLiteralClosure.alphabet_contains used),
      ordered_support (ThreeLiteralClosure.alphabet_contains present)]
    exact shape.2 raw used other present (fun eq => different (by rw [eq]))

private theorem no_opposites {r : Cl} {l : Lit} (width : r.length = 3)
    (card : (DistinctSupports.support r).card = 3) (pos : l ∈ r) (neg : opposite l ∈ r) : False := by
  have counts : (r.map Prod.fst).toFinset.card = (r.map Prod.fst).length := by
    rw [List.length_map,width]
    exact card
  have unique : (r.map Prod.fst).Nodup := by
    change ((r.map Prod.fst : List Nat) : Multiset Nat).Nodup
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp counts
  have pair : r.Pairwise (fun (x y : Lit) => x.1 ≠ y.1) := List.pairwise_map.mp unique
  let : Std.Symm (fun (x y : Lit) => x.1 ≠ y.1) := ⟨fun _ _ h => Ne.symm h⟩
  have diff : l ≠ opposite l := by
    obtain ⟨x,b⟩ := l
    cases b <;> simp [opposite]
  exact pair.forall pos neg diff rfl

private theorem survives {letters r s : Cl} (left : r ⊆ letters) (right : s ⊆ letters)
    (l : Lit) : DistinctSupports.support r ∪ DistinctSupports.support s ⊆ insert l.1 (DistinctSupports.support (ordered letters (join r s l))) := by
  intro v hv
  by_cases atPivot : v = l.1
  · exact Finset.mem_insert.mpr (.inl atPivot)
  apply Finset.mem_insert.mpr
  apply Or.inr
  rcases Finset.mem_union.mp hv with onLeft | onRight
  · obtain ⟨p,hp,name⟩ := support_mem.mp onLeft
    have remains : p ≠ l := fun eq => atPivot (name.symm.trans (congrArg Prod.fst eq))
    have after : p ∈ join r s l := List.mem_append_left _
      (List.mem_filter.mpr ⟨hp,bne_iff_ne.mpr remains⟩)
    exact support_mem.mpr ⟨p,ThreeLiteralClosure.in_ordered.mpr ⟨left hp,after⟩,name⟩
  · obtain ⟨p,hp,name⟩ := support_mem.mp onRight
    have remains : p ≠ opposite l := fun eq => atPivot (name.symm.trans
      (show p.1 = (opposite l).1 from congrArg (fun q : Lit => q.1) eq))
    have after : p ∈ join r s l := List.mem_append_right _
      (List.mem_filter.mpr ⟨hp,bne_iff_ne.mpr remains⟩)
    exact support_mem.mpr ⟨p,ThreeLiteralClosure.in_ordered.mpr ⟨right hp,after⟩,name⟩

theorem linear_resolvent_long {g : CNF Nat} (shape : LinearThree g)
    {letters r s : Cl} (hr : r ∈ g) (hs : s ∈ g) (left : r ⊆ letters) (right : s ⊆ letters)
    {l : Lit} (pos : l ∈ r) (neg : opposite l ∈ s) :
    4 ≤ (ordered letters (join r s l)).length := by
  obtain ⟨rLen,rCard⟩ := shape.1 r hr
  have different : r ≠ s := fun eq => no_opposites rLen rCard pos (eq.symm ▸ neg)
  have overlap := shape.2 r hr s hs different
  have total := Finset.card_union_add_card_inter (DistinctSupports.support r) (DistinctSupports.support s)
  rw [rCard,(shape.1 s hs).2] at total
  have cover := Finset.card_le_card (survives left right l)
  have cap := Finset.card_insert_le l.1 (DistinctSupports.support (ordered letters (join r s l)))
  have rowCap := List.toFinset_card_le ((ordered letters (join r s l)).map Prod.fst)
  rw [List.length_map] at rowCap
  change (DistinctSupports.support (ordered letters (join r s l))).card ≤ _ at rowCap
  omega

theorem seed_stable {f : CNF Nat} (shape : LinearThree f) :
    ThreeLiteralClosure.step (ThreeLiteralClosure.frame f) (ThreeLiteralClosure.keep (ThreeLiteralClosure.frame f) f) = ThreeLiteralClosure.keep (ThreeLiteralClosure.frame f) f := by
  let p := ThreeLiteralClosure.frame f
  let g := ThreeLiteralClosure.keep p f
  have seeded : g ⊆ p.2 := List.filter_sublist.subset
  have inclusion : g ⊆ ThreeLiteralClosure.step p g := ThreeLiteralClosure.step_increases seeded
  have reverse : ThreeLiteralClosure.step p g ⊆ g := by
    intro c hc
    obtain ⟨cataloged,r,seen,same⟩ := ThreeLiteralClosure.keep_membership.mp hc
    rcases List.mem_append.mp seen with old | generated
    · have fixed : ordered p.1 r = r := ThreeLiteralClosure.catalog_fixed (seeded old)
      rw [← same,fixed]
      exact old
    obtain ⟨r,hr,outer⟩ := List.mem_flatMap.mp generated
    obtain ⟨s,hs,inner⟩ := List.mem_flatMap.mp outer
    obtain ⟨l,offered,rfl⟩ := List.mem_map.mp inner
    obtain ⟨pos,neg⟩ := List.mem_filter.mp offered
    have long := linear_resolvent_long (seed_linear shape) hr hs
      (ThreeLiteralClosure.catalog_scope (seeded hr)) (ThreeLiteralClosure.catalog_scope (seeded hs))
      pos (List.contains_iff_mem.mp neg)
    have short := ThreeLiteralClosure.catalog_wide_bound (List.nodup_dedup _) cataloged
    change (ordered p.1 (join r s l)).length ≥ 4 at long
    rw [← same] at short
    omega
  change (p.2.filter ((learn g 1).map (ordered p.1)).contains) =
    p.2.filter (f.map (ordered p.1)).contains
  apply List.filter_congr
  intro r listed
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => (List.mem_filter.mp (reverse (List.mem_filter.mpr ⟨listed,h⟩))).2,
    fun h => (List.mem_filter.mp (inclusion (List.mem_filter.mpr ⟨listed,h⟩))).2⟩

theorem closure_seed {f : CNF Nat} (shape : LinearThree f) : ThreeLiteralClosure.closure f = ThreeLiteralClosure.keep (ThreeLiteralClosure.frame f) f := by
  exact Function.iterate_fixed (seed_stable shape) _

theorem checked_empty {f : CNF Nat} (shape : LinearThree f) : checked f = (true,[]) := by
  unfold checked
  rw [closure_seed shape]
  have h := seed_linear shape
  have distinct : DistinctThree (ThreeLiteralClosure.keep (ThreeLiteralClosure.frame f) f) := by
    refine ⟨h.1,?_⟩
    intro r hr s hs same
    by_contra apart
    have small := h.2 r hr s hs apart
    rw [same,Finset.inter_self,(h.1 s hs).2] at small
    omega
  exact AffineFeedback.DistinctSupport.board_empty distinct

def EmptyEvidenceSAT : Set (CNF Nat) := {f | LinearThree f ∧ checked f = (true,[]) ∧ f.Satisfiable}

open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences in
theorem emptyEvidence_npHard : NPHard encCNF EmptyEvidenceSAT := by
  apply EUThreeSAT_npHard.trans
  refine ⟨LinearEncoding.reduce,LinearEncoding.reduce_poly,fun f => ?_⟩
  have shape := (LinearEncoding.reduce_linear f).1
  exact ⟨fun h => ⟨shape,checked_empty shape,(LinearEncoding.reduce_preserves f).mpr h⟩,
    fun h => (LinearEncoding.reduce_preserves f).mp h.2.2⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.ShortResolution.LinearBarrier

