import ResidualProbeSharedSeedPairCoverUnitGuardStall

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.UnitGuardStall

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin readWeight encWeightedQuery)
open FactoredRewrite.Partial.Closure

private theorem budget_enough (width : Nat) (q : FixedPadding.Query) : 3 ≤ (pad width q).2 := by
  change 3 ≤ q.2+FixedPadding.size width
  rw [size_formula]
  omega

theorem unit_edge_excluded_empty (q : WeightedQuery) (enough : 2 ≤ q.2)
    (unit : ∀ x ∈ vertices q.1.1, readWeight q.1.2 x = 1) : AvoidingEdge.excluded q = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x excluded
  obtain ⟨live,over⟩ := (AvoidingEdge.excluded_iff q x).mp excluded
  rw [unit x live] at over
  rcases over with single | ⟨e,he,_,_,after⟩
  · omega
  · have price : AvoidingEdge.edgePrice q.1.2 e ≤ 1 :=
      (min_le_left ..).trans_eq (unit e.1 (vertices_iff.mpr ⟨e,he,.inl rfl⟩))
    omega

theorem unit_triangle_excluded_empty (q : WeightedQuery) (enough : 3 ≤ q.2)
    (unit : ∀ x ∈ vertices q.1.1, readWeight q.1.2 x = 1) : AvoidingTriangle.excluded q = [] := by
  have edgeEmpty := unit_edge_excluded_empty q (by omega) unit
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x excluded
  rcases (AvoidingTriangle.excluded_iff q x).mp excluded with old | ⟨live,t,ht,_,_,_,over⟩
  · exact List.not_mem_nil (edgeEmpty ▸ old)
  · obtain ⟨a,b,c,_,_,_,_,_⟩ := AvoidingTriangle.mem_triangles.mp ht
    have price : AvoidingTriangle.trianglePrice q.1.2 t = 2 := by
      simp [AvoidingTriangle.trianglePrice,unit _ a,unit _ b,unit _ c]
    rw [unit _ live,price] at over
    omega

theorem pad_edge_empty (width : Nat) (q : FixedPadding.Query) : AvoidingEdge.excluded (pad width q) = [] :=
  unit_edge_excluded_empty _ (by have := budget_enough width q; omega) (fun _ => active_unit width q)

theorem pad_triangle_empty (width : Nat) (q : FixedPadding.Query) :
    AvoidingTriangle.excluded (pad width q) = [] :=
  unit_triangle_excluded_empty _ (budget_enough width q) (fun _ => active_unit width q)

theorem threshold_stops (width : Nat) (q : FixedPadding.Query) : Threshold.step width (pad width q) = none := by
  have affordable (x : Nat) (hx : x ∈ vertices (pad width q).1.1) : readWeight (pad width q).1.2 x ≤ (pad width q).2 := by
    rw [active_unit width q hx]
    have := budget_enough width q
    omega
  exact (Threshold.no_move_iff _ _).mpr (.inr
    ⟨(Threshold.no_forced_iff_affordable _).mpr affordable,FixedPadding.boundary_search_refuses _ _ _ _⟩)

theorem threshold_declines (width : Nat) (q : FixedPadding.Query) :
    Threshold.portfolio width (pad width q) = none := by
  have fixed : Threshold.close width (pad width q) = pad width q :=
    Threshold.close_eq_at_stop (i := 0) (Nat.zero_le _) (threshold_stops width q)
  have unchanged : Closure.close width (pad width q) = pad width q :=
    FixedPadding.closes_unchanged width q.1 (pad width q).1.2 (pad width q).2
  have room : 3 ≤ FixedPadding.size width := by rw [size_formula]; omega
  have marker : (0,FixedPadding.size width) ∈ (pad width q).1.1 := FixedPadding.guard_edge (by omega)
  have alive : (pad width q).1.1 ≠ [] := fun empty => List.not_mem_nil (empty ▸ marker)
  have regular : pad width q ≠ WeightedTwins.rejected := by
    intro same
    have hit : (0,FixedPadding.size width) ∈ WeightedTwins.rejected.1.1 := same ▸ marker
    have bad := congrArg Prod.snd (List.mem_singleton.mp hit)
    dsimp at bad
    omega
  simp [Threshold.portfolio,Threshold.solve,Closure.solve,fixed,unchanged,finish,regular,alive]

theorem portfolio_declines (width : Nat) (q : FixedPadding.Query) :
    AvoidingTriangle.portfolio width (pad width q) = none := by
  simp [AvoidingTriangle.portfolio,AvoidingTriangle.forced,pad_triangle_empty,
    AvoidingEdge.portfolio,AvoidingEdge.forced,pad_edge_empty,FixedPadding.neighborsOf,
    threshold_declines]

private abbrev N := encNat
private abbrev B := encBool
private abbrev Es := encList (encPair N N)
private abbrev I := encPair Es N
private abbrev W := encWeightedQuery

theorem pad_poly (width : Nat) : ComputableInPolyTime (pad width) I W :=
  TriangleFreeHard.unit_poly.comp
    (((FixedPadding.graph_poly width).comp (fst Es N)).prod
      (binary_add' (snd Es N) (const (FixedPadding.size width))))

def Declined (width : Nat) (q : WeightedQuery) : Prop :=
  AvoidingTriangle.portfolio width q = none ∧ ∀ x ∈ vertices q.1.1, readWeight q.1.2 x = 1

def DeclinedCover (width : Nat) : Set WeightedQuery := {q | Declined width q ∧ weightedWithin q}

theorem vertex_cover_to_declined (width : Nat) :
    PolyTimeReducible encVertexCoverInstance W VertexCover (DeclinedCover width) := by
  let reduce := DoubleCover.Tie.FixedPoint.reduce
  refine ⟨pad width ∘ reduce,(pad_poly width).comp DoubleCover.Tie.FixedPoint.reduce_poly,fun q => ?_⟩
  have answer := (pad_exact width (reduce q)).trans (DoubleCover.Tie.FixedPoint.reduce_correct q)
  have declined : Declined width (pad width (reduce q)) :=
    ⟨portfolio_declines width _,fun _ => active_unit width _⟩
  exact answer.symm.trans ⟨fun yes => ⟨declined,yes⟩,And.right⟩

theorem declined_cover_npHard (width : Nat) : NPHard W (DeclinedCover width) :=
  VertexCover_npComplete.2.trans (vertex_cover_to_declined width)

theorem P_eq_NP_of_declined_solver (width : Nat) (ask : WeightedQuery → Bool)
    (time : ComputableInPolyTime ask W B)
    (correct : ∀ q, Declined width q → (ask q = true ↔ weightedWithin q))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply VertexCover_npComplete.P_eq_NP_of_mem_P _ enc
  let reduce := DoubleCover.Tie.FixedPoint.reduce
  refine ⟨ask ∘ pad width ∘ reduce,time.comp ((pad_poly width).comp DoubleCover.Tie.FixedPoint.reduce_poly),
    fun q => ?_⟩
  have declined : Declined width (pad width (reduce q)) :=
    ⟨portfolio_declines width _,fun _ => active_unit width _⟩
  exact ((correct _ declined).trans ((pad_exact width _).trans
    (DoubleCover.Tie.FixedPoint.reduce_correct q))).symm

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.UnitGuardStall
