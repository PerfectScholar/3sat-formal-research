import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourTwoPortBounded
import ResidualColourTilePartialScan

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount.CommonPair

open ColourApexFold (Edge adjacent induce)
open ColourApexFold.SquareParityPadding (Scoped)
open ColourApexFold.TwoPortProjection (Enclosed exterior exterior_member interior interior_member phaseColour)
open ColourApexFold.TwoPortProjection.Discovery (Cut frame component mem_available mem_component component_enclosed)
open ColourApexFold.TilePartialScan (parts)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

set_option maxRecDepth 14000
set_option maxHeartbeats 3500000

private theorem induce_nested (g : ColourGraph) (a b : List Nat) (hb : b ⊆ a) :
    induce (induce g a) b = induce g b := by
  unfold induce
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.contains_iff_mem]
  exact ⟨fun has => has.1,fun has => ⟨has,⟨hb has.1,hb has.2⟩⟩⟩

private theorem remove_append (g : ColourGraph) (a b : List Nat) :
    exterior (exterior g a) b = exterior g (a ++ b) := by
  have names : (exterior g a).1.filter (fun x => !b.contains x) =
      g.1.filter (fun x => !(a ++ b).contains x) := by
    change (g.1.filter fun x => !a.contains x).filter _ = _
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    simp only [List.contains_append]
    cases a.contains x <;> cases b.contains x <;> rfl
  change induce (exterior g a) _ = exterior g (a ++ b)
  rw [names]
  apply induce_nested
  intro x hx
  have hx' := (exterior_member (g := g) (r := a ++ b)).mp hx
  exact exterior_member.mpr ⟨hx'.1,fun contained => hx'.2 (List.mem_append_left _ contained)⟩

private theorem kept_inner {g : ColourGraph} {e : Edge} {a b : List Nat}
    (first : Enclosed g e a) (last : Enclosed g e b) (apart : a.Disjoint b) :
    interior (exterior g a) e b = interior g e b := by
  apply induce_nested
  intro x hx
  apply exterior_member.mpr
  rcases (interior_member (g := g) (e := e) (r := b)).mp hx with h | h | h
  · exact h.symm ▸ ⟨last.primary,first.primaryOutside⟩
  · exact h.symm ▸ ⟨last.secondary,first.secondaryOutside⟩
  · exact ⟨last.contained h,fun cross => apart cross h⟩

private theorem remains_closed {g : ColourGraph} {e : Edge} {a b : List Nat}
    (first : Enclosed g e a) (last : Enclosed g e b) (apart : a.Disjoint b) :
    Enclosed (exterior g a) e b := by
  refine ⟨exterior_member.mpr ⟨last.primary,first.primaryOutside⟩,
    exterior_member.mpr ⟨last.secondary,first.secondaryOutside⟩,last.distinct,
    fun x hx => exterior_member.mpr ⟨last.contained hx,fun conflict => apart conflict hx⟩,
    last.primaryOutside,last.secondaryOutside,?_⟩
  intro x hx y hy adjacentEdge
  have live : x ∈ (exterior g a).1 :=
    exterior_member.mpr ⟨last.contained hx,fun conflict => apart conflict hx⟩
  exact last.isolated x hx y (exterior_member.mp hy).1
    ((ColourApexFold.induced_adjacent (g := g) live hy).symm.trans adjacentEdge)

def pieces (q : Cut) : List (List Nat) := parts (frame q)

private theorem listed_seed {q : Cut} {r : List Nat} (used : r ∈ pieces q) :
    ∃ seed ∈ (frame q).1, r = component (frame q,seed) := by
  obtain ⟨s,hs,same⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact ⟨s,hs,same.symm⟩

theorem pieces_closed {q : Cut} (live : Ports q.1 q.2) (distinct : q.2.1 ≠ q.2.2)
    {r : List Nat} (used : r ∈ pieces q) : Enclosed q.1 q.2 r := by
  obtain ⟨s,_,rfl⟩ := listed_seed used
  exact component_enclosed live.first live.second distinct

theorem pieces_separate (q : Cut) : (pieces q).Pairwise List.Disjoint := by
  apply List.Nodup.pairwise_of_forall_ne (List.nodup_dedup _)
  intro a ha b hb different x inA inB
  obtain ⟨v,_,rfl⟩ := listed_seed ha
  obtain ⟨w,_,rfl⟩ := listed_seed hb
  have va := (mem_component.mp inA).2
  have wb := (mem_component.mp inB).2
  have joined := va.trans (TerminalCut.walk_reverse wb)
  exact different (TerminalCut.Ports.flood_same joined)

theorem pieces_cover {q : Cut} {v : Nat} (live : v ∈ q.1.1) (first : v ≠ q.2.1) (second : v ≠ q.2.2) :
    v ∈ (pieces q).flatten := by
  have seed : v ∈ (frame q).1 := mem_available.mpr ⟨live,first,second⟩
  exact List.mem_flatten.mpr ⟨_,ColourApexFold.TilePartialScan.component_listed seed,
    mem_component.mpr ⟨seed,.refl⟩⟩

def partsToCount (q : Cut) : List ColourGraph :=
  exterior q.1 (pieces q).flatten :: (pieces q).map (interior q.1 q.2)

private theorem remaining_ports {g : ColourGraph} {e : Edge} {regions : List (List Nat)}
    (ports : Ports g e) (closed : ∀ r ∈ regions, Enclosed g e r) :
    Ports (exterior g regions.flatten) e := by
  refine ⟨exterior_member.mpr ⟨ports.first,?_⟩,exterior_member.mpr ⟨ports.second,?_⟩⟩
  · intro used
    obtain ⟨r,listed,inside⟩ := List.mem_flatten.mp used
    exact (closed r listed).primaryOutside inside
  · intro used
    obtain ⟨r,listed,inside⟩ := List.mem_flatten.mp used
    exact (closed r listed).secondaryOutside inside

private theorem phase_congr {a b : ColourGraph} {e : Edge} (h : a = b)
    (p : Ports a e) (q : Ports b e) (same : Bool) : phaseCount p same = phaseCount q same := by
  subst b
  rfl

theorem phase_count_many {g : ColourGraph} {e : Edge} {regions : List (List Nat)} (live : Ports g e) (scope : Scoped g)
    (closed : ∀ r ∈ regions, Enclosed g e r) (apart : regions.Pairwise List.Disjoint) (same : Bool) :
    phaseCount live same =
      ((regions.map fun r => phaseCount (innerPorts g e r) same).prod) *
        phaseCount (remaining_ports live closed) same := by
  induction regions generalizing g with
  | nil =>
    have keep : exterior g [] = g := by
      unfold exterior induce
      simp only [List.contains_nil,Bool.not_false,List.filter_true]
      congr 1
      apply List.filter_eq_self.mpr
      intro uv used
      have ends := scope uv used
      exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr ends.1,List.contains_iff_mem.mpr ends.2⟩
    simpa using phase_congr keep.symm live (remaining_ports live closed) same
  | cons first rest ih =>
    have primary := closed first List.mem_cons_self
    have separate := List.pairwise_cons.mp apart
    have next (r : List Nat) (used : r ∈ rest) : Enclosed (exterior g first) e r :=
      remains_closed primary (closed r (List.mem_cons_of_mem _ used)) (separate.1 r used)
    have factors :
        (rest.map fun r => phaseCount (innerPorts (exterior g first) e r) same) =
          rest.map fun r => phaseCount (innerPorts g e r) same := by
      apply List.map_congr_left
      intro r used
      exact phase_congr (kept_inner primary (closed r (List.mem_cons_of_mem _ used)) (separate.1 r used)) _ _ same
    have ending : phaseCount (remaining_ports (outerPorts primary) next) same =
        phaseCount (remaining_ports live closed) same :=
      phase_congr (remove_append g first rest.flatten) _ _ same
    change phaseCount (wholePorts primary) same = _
    have split := pinned_split_count primary (0,phaseColour same)
    change phaseCount (wholePorts primary) same =
      phaseCount (innerPorts g e first) same * phaseCount (outerPorts primary) same at split
    rw [split,ih (outerPorts primary) (ColourApexFold.TwoPortProjection.exterior_scoped _ _) next separate.2,factors,ending,List.map_cons,List.prod_cons,Nat.mul_assoc]

noncomputable def factors (q : Cut) (live : Ports q.1 q.2) (different : q.2.1 ≠ q.2.2) (same : Bool) :
    List Nat :=
  phaseCount (remaining_ports live (fun _ used => pieces_closed live different used)) same ::
    (pieces q).map (fun r => phaseCount (innerPorts q.1 q.2 r) same)

theorem pieces_phase_factor {q : Cut} (live : Ports q.1 q.2) (different : q.2.1 ≠ q.2.2)
    (scope : Scoped q.1) (same : Bool) :
    phaseCount live same = (factors q live different same).prod := by
  rw [phase_count_many live scope (fun _ used => pieces_closed live different used) (pieces_separate q),
    factors,List.prod_cons,Nat.mul_comm]

theorem counted_parts_scoped {q : Cut} {g : ColourGraph} (used : g ∈ partsToCount q) : Scoped g := by
  rcases List.mem_cons.mp used with rfl | piece
  · exact ColourApexFold.TwoPortProjection.exterior_scoped _ _
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp piece
    exact ColourApexFold.OnePortPeel.induced_scope _ _

private theorem free_member {g : ColourGraph} {e : Edge} {v : Nat} :
    v ∈ (g.1.dedup.filter fun w => w != e.1 && w != e.2) ↔
      v ∈ g.1 ∧ v ≠ e.1 ∧ v ≠ e.2 := by
  simp [Bool.and_eq_true,bne_iff_ne]

theorem counted_parts_budget {q : Cut} {cap : Nat} (small : ∀ r ∈ pieces q, r.length ≤ cap)
    {g : ColourGraph} (used : g ∈ partsToCount q) :
    (g.1.dedup.filter fun v => v != q.2.1 && v != q.2.2).length ≤ cap := by
  rcases List.mem_cons.mp used with rfl | piece
  · have empty : ((exterior q.1 (pieces q).flatten).1.dedup.filter
        fun v => v != q.2.1 && v != q.2.2) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v entry
      obtain ⟨here,first,second⟩ := free_member.mp entry
      exact (exterior_member.mp here).2 (pieces_cover (exterior_member.mp here).1 first second)
    rw [empty]
    exact Nat.zero_le _
  · obtain ⟨r,listed,rfl⟩ := List.mem_map.mp piece
    apply Nat.le_trans _ (small r listed)
    apply List.Nodup.length_le_of_subset ((List.nodup_dedup _).filter _)
    intro v entry
    obtain ⟨here,first,second⟩ := free_member.mp entry
    exact ((interior_member.mp here).resolve_left first).resolve_left second

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount.CommonPair
