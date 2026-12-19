import ResidualProbeSharedSeedPairCoverIndependentJoinNative
import ResidualProbeSharedSeedPairCoverUnitGuardStallNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.IndependentJoin

open TwinQuotient (WeightedQuery)
open DoubleCover.Tie.FixedPoint (Adjoins)
open FactoredRewrite.Partial.Closure

private def hubs (w : Nat) (g : Edges) : List Nat :=
  (vertices (FixedPadding.graph w g)).filter fun x => decide (x < FixedPadding.hubCount w)

private theorem hubs_lt_size (w : Nat) : FixedPadding.hubCount w < FixedPadding.size w := by
  rw [UnitGuardStall.size_formula]
  unfold FixedPadding.hubCount
  omega

private theorem mem_hubs {w : Nat} {g : Edges} {x : Nat} :
    x ∈ hubs w g ↔ x < FixedPadding.hubCount w := by
  simp only [hubs,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun small => ⟨FixedPadding.mem_vertices_graph.mpr
    (.inl (by have := hubs_lt_size w; omega)),small⟩⟩

theorem padded_hubs_valid (w : Nat) (g : Edges) : Valid (FixedPadding.graph w g) (hubs w g) := by
  refine ⟨?_,(List.nodup_dedup _).filter _,fun _ hx => (List.mem_filter.mp hx).1,?_,?_⟩
  · intro empty
    have zero : 0 ∈ hubs w g := mem_hubs.mpr (by simp [FixedPadding.hubCount])
    exact List.not_mem_nil (empty ▸ zero)
  · intro e mem both
    have left := mem_hubs.mp both.1
    have right := mem_hubs.mp both.2
    have size := hubs_lt_size w
    rcases FixedPadding.mem_graph.mp mem with ⟨p,_,rfl⟩ | ⟨i,hi,arm⟩ | ⟨x,hx,rfl⟩ | ⟨h,hh,x,tx,rfl⟩
    · simp only [FixedPadding.lift] at left
      omega
    · have hb := (FixedPadding.arm_scope hi (RookInducedClaw.edge_names arm).1).1
      omega
    · dsimp at right
      omega
    · rcases FixedPadding.mem_targets.mp tx with bounds | ⟨v,_,eq⟩
      · exact (Nat.not_le_of_gt right) bounds.1
      · change x < FixedPadding.hubCount w at right
        rw [← eq,FixedPadding.lift] at right
        omega
  · intro x hx y hy
    obtain ⟨live,other⟩ := mem_outside.mp hy
    exact .inl (FixedPadding.join_edge (mem_hubs.mp hx) live
      (Nat.le_of_not_gt fun small => other (mem_hubs.mpr small)))

private theorem mate_only_hubs {w : Nat} {g : Edges} {x : Nat}
    (linked : Adjoins (FixedPadding.graph w g) (FixedPadding.size w) x) :
    x < FixedPadding.hubCount w := by
  have bank := hubs_lt_size w
  have zero : 0 < FixedPadding.hubCount w := by simp [FixedPadding.hubCount]
  rcases linked with directed | backward
  · rcases FixedPadding.mem_graph.mp directed with ⟨p,_,same⟩ | ⟨i,hi,arm⟩ |
        ⟨v,hv,same⟩ | ⟨h,hh,v,_,same⟩
    · have eq := congrArg Prod.fst same
      dsimp [FixedPadding.lift] at eq
      omega
    · have beyond := (FixedPadding.arm_scope hi (RookInducedClaw.edge_names arm).1).2
      exact (Nat.lt_irrefl _ beyond).elim
    · have eq := congrArg Prod.fst same
      dsimp at eq
      omega
    · have eq := congrArg Prod.fst same
      dsimp at eq
      omega
  · rcases FixedPadding.mem_graph.mp backward with ⟨p,_,same⟩ | ⟨i,hi,arm⟩ |
        ⟨v,hv,same⟩ | ⟨h,hh,v,_,same⟩
    · have eq := congrArg Prod.snd same
      dsimp [FixedPadding.lift] at eq
      omega
    · have beyond := (FixedPadding.arm_scope hi (RookInducedClaw.edge_names arm).2).2
      exact (Nat.lt_irrefl _ beyond).elim
    · have a := congrArg Prod.fst same
      have b := congrArg Prod.snd same
      dsimp at a b
      omega
    · have eq := congrArg Prod.fst same
      dsimp at eq
      omega

theorem padded_hubs_unique (w : Nat) (g : Edges) {side : List Nat}
    (valid : Valid (FixedPadding.graph w g) side) (x : Nat) :
    x ∈ side ↔ x < FixedPadding.hubCount w := by
  let graph := FixedPadding.graph w g
  have canonical := padded_hubs_valid w g
  have symm {a b : Nat} (h : Adjoins graph a b) : Adjoins graph b a := h.symm
  have noInside {a b : Nat} (ha : a ∈ side) (hb : b ∈ side) (join : Adjoins graph a b) : False :=
    join.elim (fun mem => valid.independent (a,b) mem ⟨ha,hb⟩)
      (fun mem => valid.independent (b,a) mem ⟨hb,ha⟩)
  by_cases shares : ∃ v ∈ side, v < FixedPadding.hubCount w
  · obtain ⟨v,hv,small⟩ := shares
    constructor
    · intro hx
      by_contra large
      have link := canonical.complete v (mem_hubs.mpr small) x
        (mem_outside.mpr ⟨valid.active hx,fun h => large (mem_hubs.mp h)⟩)
      exact noInside hv hx link
    · intro smallX
      by_contra absent
      have mem : x ∈ hubs w g := mem_hubs.mpr smallX
      have link := valid.complete v hv x (mem_outside.mpr ⟨canonical.active mem,absent⟩)
      have impossible := canonical.independent
      exact link.elim (fun h => impossible (v,x) h ⟨mem_hubs.mpr small,mem⟩)
        (fun h => impossible (x,v) h ⟨mem,mem_hubs.mpr small⟩)
  · exfalso
    have bank := hubs_lt_size w
    have nonhub (v : Nat) (hv : v ∈ side) : ¬ v < FixedPadding.hubCount w :=
      fun small => shares ⟨v,hv,small⟩
    let mate := FixedPadding.size w
    have mateLive : mate ∈ vertices graph := FixedPadding.mem_vertices_graph.mpr (.inl (by omega))
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil side valid.nonempty
    have mateIn : mate ∈ side := by
      by_contra absent
      exact nonhub v hv (mate_only_hubs (symm (valid.complete v hv mate (mem_outside.mpr ⟨mateLive,absent⟩))))
    have outsideIn (u : Nat) (live : u ∈ vertices graph) (big : FixedPadding.hubCount w ≤ u) : u ∈ side := by
      by_contra absent
      exact Nat.not_lt_of_ge big (mate_only_hubs
        (valid.complete mate mateIn u (mem_outside.mpr ⟨live,absent⟩)))
    let a := FixedPadding.hubCount w
    let b := FixedPadding.size w+a
    have e : (a,b) ∈ graph := FixedPadding.guard_edge bank
    exact valid.independent (a,b) e ⟨outsideIn a (vertices_iff.mpr ⟨_,e,.inl rfl⟩) le_rfl,
      outsideIn b (vertices_iff.mpr ⟨_,e,.inr rfl⟩) (Nat.le_add_left ..)⟩

theorem padded_discovery (w : Nat) (q : FixedPadding.Query) :
    ∃ side, discover (UnitGuardStall.pad w q).1.1 = some side ∧
      ∀ x, x ∈ side ↔ x < FixedPadding.hubCount w := by
  have someSide := (discover_iff (FixedPadding.graph w q.1)).mpr ⟨_,padded_hubs_valid w q.1⟩
  obtain ⟨side,found⟩ := Option.isSome_iff_exists.mp someSide
  exact ⟨side,found,padded_hubs_unique w q.1 (discover_valid found)⟩

theorem padded_no_leaf {w : Nat} (wide : 1 ≤ w) (g : Edges) :
    LeafCredit.findLeaf (FixedPadding.graph w g) = none := by
  let graph := FixedPadding.graph w g
  let n := FixedPadding.hubCount w
  let m := FixedPadding.size w
  have bank : n < m := hubs_lt_size w
  have known := padded_hubs_valid w g
  apply (LeafCredit.find_leaf_none _).mpr
  intro v live u tip
  have same {a b : Nat} (left : Adjoins graph v a) (right : Adjoins graph v b) : a = b :=
    (tip.incident left).trans (tip.incident right).symm
  by_cases inside : v ∈ hubs w g
  · have aLive : n ∈ vertices graph := FixedPadding.mem_vertices_graph.mpr (.inl (by omega))
    have bLive : m ∈ vertices graph := FixedPadding.mem_vertices_graph.mpr (.inl (by omega))
    have a := known.complete v inside n (mem_outside.mpr ⟨aLive,fun k => Nat.lt_irrefl _ (mem_hubs.mp k)⟩)
    have b := known.complete v inside m (mem_outside.mpr ⟨bLive,fun k => Nat.not_lt_of_ge bank.le (mem_hubs.mp k)⟩)
    exact bank.ne (same a b)
  · have other := mem_outside.mpr ⟨live,inside⟩
    have a := known.complete 0 (mem_hubs.mpr (by simp [FixedPadding.hubCount])) v other
    have b := known.complete 1 (mem_hubs.mpr (by unfold FixedPadding.hubCount; omega)) v other
    exact Nat.zero_ne_one (same a.symm b.symm)

private def single (b : Nat) : FixedPadding.Query := ([(10,11)],b)

private def contracted (b : Nat) : WeightedQuery :=
  FixedPadding.commitPeel (UnitGuardStall.pad 1 (single b)) [0,1]

theorem full_portfolio_controls :
    AvoidingTriangle.portfolio 1 (UnitGuardStall.pad 1 (single 1)) = none ∧
    AvoidingTriangle.portfolio 1 (UnitGuardStall.pad 1 (single 0)) = none ∧
    reduce (UnitGuardStall.pad 1 (single 1)) = some (contracted 1) ∧
    reduce (UnitGuardStall.pad 1 (single 0)) = some (contracted 0) ∧
    (vertices (contracted 1).1.1).length = 26 ∧
    (contracted 1).2 = 13 ∧ (contracted 0).2 = 12 ∧
    portfolio 1 (UnitGuardStall.pad 1 (single 1)) = some true ∧
    portfolio 1 (UnitGuardStall.pad 1 (single 0)) = some false := by
  have a : reduce (UnitGuardStall.pad 1 (single 1)) = some (contracted 1) := by decide +kernel
  have b : reduce (UnitGuardStall.pad 1 (single 0)) = some (contracted 0) := by decide +kernel
  have yes := solve_after_reduce a (show LeafCredit.solve (contracted 1) = some true by decide +kernel)
  have no := solve_after_reduce b (show LeafCredit.solve (contracted 0) = some false by decide +kernel)
  exact ⟨UnitGuardStall.portfolio_declines 1 _,UnitGuardStall.portfolio_declines 1 _,a,b,
    by decide +kernel,by decide +kernel,by decide +kernel,by simp [portfolio,yes],by simp [portfolio,no]⟩

private def weightedRect (b : Nat) : WeightedQuery :=
  (([(1,3),(1,4),(2,3),(2,4)],[(1,8),(2,9),(3,1),(4,2)]),b)

theorem exterior_can_decide_without_residual :
    reduce (weightedRect 3) = some accepted ∧ reduce (weightedRect 2) = some WeightedTwins.rejected := by
  decide +kernel

theorem non_join_declined : discover [(0,1),(1,2),(2,3),(3,4),(4,0)] = none := by
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.IndependentJoin
