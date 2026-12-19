import ResidualColourHighGirthAlterationParameters
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointLocalPositionsSparseSeeds

namespace CanonicalResidual.ColourApexFold

/-- The graph needs more than `q` colours, and every proper induced subgraph uses at most `q`. -/
def VertexCritical (g : Graph) (q : Nat) : Prop :=
  ¬ Colourable g q ∧ ∀ r : List Nat, r ⊆ g.1 → (∃ v ∈ g.1, v ∉ r) → Colourable (induce g r) q

end CanonicalResidual.ColourApexFold

namespace CanonicalResidual.HighGirthAlteration

open scoped BigOperators
open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
open StarHorn.Probe.Joint.LocalPositions.Sparse (LongCycles asSimple)
open ColourApexFold (adjacent adjacent_iff)
open ColourApexFold.SquareParityPadding (Scoped Loopless)
open ColourApexFold.TwoPortProjection.Discovery (neighbours mem_neighbours)

noncomputable section

local instance (priority := low) (p : Prop) : Decidable p := Classical.propDecidable p

set_option maxRecDepth 18000
set_option maxHeartbeats 2450000

private def ProperWith {n : Nat} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) {q : Nat}
    (p : Fin n → Fin q) : Prop := ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → p u ≠ p v

private theorem colour_class_independent {n q : Nat} {G : SimpleGraph (Fin n)}
    {s : Finset (Fin n)} {p : Fin n → Fin q} (good : ProperWith G s p) (c : Fin q)
    {t : Finset (Fin n)} (sub : t ⊆ s.filter (fun x => p x = c)) : IndependentSet G t := by
  apply Set.disjoint_left.mpr
  intro edge inPairs inG
  induction edge using Sym2.ind with
  | h u v =>
    obtain ⟨hu,hv⟩ := Finset.mk_mem_sym2_iff.mp (Finset.mem_filter.mp inPairs).1
    obtain ⟨uIn,uEq⟩ := Finset.mem_filter.mp (sub hu)
    obtain ⟨vIn,vEq⟩ := Finset.mem_filter.mp (sub hv)
    exact good u uIn v vIn ((G.mem_edgeSet).mp inG) (uEq.trans vEq.symm)

private theorem many_colours_required {n k q : Nat} {G : SimpleGraph (Fin n)}
    {s : Finset (Fin n)} (large : q*k < s.card) (noIndependent : ¬ hasLargeIndependent G k) :
    ¬ ∃ p : Fin n → Fin q, ProperWith G s p := by
  classical
  rintro ⟨p,proper⟩
  have small (c : Fin q) : (s.filter (fun v => p v = c)).card ≤ k := by
    by_contra! beyond
    obtain ⟨t,sub,equal⟩ := Finset.exists_subset_card_eq beyond.le
    exact noIndependent ⟨t,equal,colour_class_independent proper c sub⟩
  have partition : s.card = ∑ c : Fin q,(s.filter (fun v => p v = c)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have capacity : (∑ c : Fin q,(s.filter (fun v => p v = c)).card) ≤ ∑ _ : Fin q,k :=
    Finset.sum_le_sum (fun c _ => small c)
  have seats : (∑ _ : Fin q,k) = q*k := by simp
  rw [← partition,seats] at capacity
  exact (Nat.not_le_of_gt large) capacity

private def neighboursIn {n : Nat} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  s.filter (fun u => G.Adj v u)

private theorem extend_colour {n q : Nat} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)} {x : Fin n}
    (small : (neighboursIn G s x).card < q) {p : Fin n → Fin q}
    (prior : ProperWith G (s.erase x) p) : ∃ p : Fin n → Fin q, ProperWith G s p := by
  classical
  let blocked := (neighboursIn G s x).image p
  have room : blocked.card < q := Finset.card_image_le.trans_lt small
  have spare : ∃ c : Fin q,c ∉ blocked := by
    by_contra! all
    have sub : (Finset.univ : Finset (Fin q)) ⊆ blocked := fun a _ => all a
    have limit := Finset.card_le_card sub
    simp only [Finset.card_univ,Fintype.card_fin] at limit
    omega
  obtain ⟨c,available⟩ := spare
  let fill : Fin n → Fin q := fun v => if v = x then c else p v
  refine ⟨fill,?_⟩
  have new {v : Fin n} (vIn : v ∈ s) (edge : G.Adj x v) : fill x ≠ fill v := by
    simp only [fill,ite_true,edge.ne.symm,ite_false]
    intro same
    exact available (Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨vIn,edge⟩,same.symm⟩)
  intro u hu v hv near
  by_cases left : u = x
  · subst u
    exact new hv near
  by_cases right : v = x
  · subst v
    exact (new hu near.symm).symm
  simpa [fill,left,right] using prior u (Finset.mem_erase.mpr ⟨left,hu⟩)
    v (Finset.mem_erase.mpr ⟨right,hv⟩) near

private theorem critical_subset {n q : Nat} (G : SimpleGraph (Fin n)) (s : Finset (Fin n))
    (blocked : ¬ ∃ p : Fin n → Fin q, ProperWith G s p) :
    ∃ t ⊆ s, (¬ ∃ p : Fin n → Fin q, ProperWith G t p) ∧
      ∀ u ⊂ t, ∃ p : Fin n → Fin q, ProperWith G u p := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases smaller : ∃ t ⊂ s, ¬ ∃ p : Fin n → Fin q, ProperWith G t p
    · obtain ⟨t,strict,bad⟩ := smaller
      obtain ⟨u,sub,stillBad,minimal⟩ := ih t strict bad
      exact ⟨u,sub.trans (Finset.ssubset_iff_subset_ne.mp strict).1,stillBad,minimal⟩
    · refine ⟨s,fun _ h => h,blocked,fun t strict => ?_⟩
      by_contra bad
      exact smaller ⟨t,strict,bad⟩

private theorem critical_min_degree {n q : Nat} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)}
    (blocked : ¬ ∃ p : Fin n → Fin q, ProperWith G s p)
    (minimal : ∀ t ⊂ s, ∃ p : Fin n → Fin q, ProperWith G t p) :
    ∀ x ∈ s, q ≤ (neighboursIn G s x).card := by
  intro x live
  by_contra! small
  obtain ⟨p,good⟩ := minimal (s.erase x) (Finset.erase_ssubset live)
  exact blocked (extend_colour small good)

private def encode {n : Nat} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : ColourApexFold.Graph :=
  (s.toList.map Fin.val,((s.product s).filter (fun e => G.Adj e.1 e.2)).toList.map
    (fun e => (e.1.val,e.2.val)))

private theorem vertex_of_encode {n : Nat} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)} {x : Nat} :
    x ∈ (encode G s).1 ↔ ∃ a ∈ s,a.val = x := by
  change x ∈ s.toList.map Fin.val ↔ _
  simp [List.mem_map]

private theorem edge_of_encode {n : Nat} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)} {x y : Nat} :
    (x,y) ∈ (encode G s).2 ↔ ∃ (a b : Fin n),a ∈ s ∧ b ∈ s ∧ G.Adj a b ∧ a.val = x ∧ b.val = y := by
  constructor
  · intro used
    obtain ⟨⟨a,b⟩,seen,eq⟩ := List.mem_map.mp used
    obtain ⟨inSet,edge⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp seen)
    obtain ⟨first,last⟩ := Finset.mem_product.mp inSet
    obtain ⟨left,right⟩ := Prod.mk.inj eq
    exact ⟨a,b,first,last,edge,left,right⟩
  · rintro ⟨a,b,ha,hb,near,rfl,rfl⟩
    exact List.mem_map.mpr ⟨(a,b),Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha,hb⟩,near⟩),rfl⟩

private theorem adjacency_of_encode {n : Nat} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)} {x y : Nat} :
    adjacent (encode G s) x y = true ↔
      ∃ (a b : Fin n),a ∈ s ∧ b ∈ s ∧ G.Adj a b ∧ a.val = x ∧ b.val = y := by
  rw [adjacent_iff]
  constructor
  · rintro (forward | reverse)
    · exact edge_of_encode.mp forward
    · obtain ⟨a,b,ha,hb,link,left,right⟩ := edge_of_encode.mp reverse
      exact ⟨b,a,hb,ha,link.symm,right,left⟩
  · exact fun connected => Or.inl (edge_of_encode.mpr connected)

private theorem encode_link {n : Nat} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ s) (hb : b ∈ s) :
    adjacent (encode G s) a.val b.val = true ↔ G.Adj a b := by
  constructor
  · intro link
    obtain ⟨u,v,_,_,edge,left,right⟩ := adjacency_of_encode.mp link
    obtain rfl : u = a := Fin.ext left
    obtain rfl : v = b := Fin.ext right
    exact edge
  · exact fun near => adjacency_of_encode.mpr ⟨a,b,ha,hb,near,rfl,rfl⟩

private theorem encode_scope {n : Nat} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Scoped (encode G s) := by
  rintro ⟨u,v⟩ used
  obtain ⟨a,b,ha,hb,_,rfl,rfl⟩ := edge_of_encode.mp used
  exact ⟨vertex_of_encode.mpr ⟨a,ha,rfl⟩,vertex_of_encode.mpr ⟨b,hb,rfl⟩⟩

private theorem encode_loopless {n : Nat} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Loopless (encode G s) := by
  rintro ⟨u,v⟩ used same
  obtain ⟨a,b,_,_,near,rfl,rfl⟩ := edge_of_encode.mp used
  exact near.ne (Fin.ext same)

private theorem encode_degree {n cap : Nat} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)}
    (large : ∀ x ∈ s, cap+3 ≤ (neighboursIn G s x).card) :
    StarHorn.Probe.ShortCycles.LargeDegree (encode G s) cap := by
  intro x live
  obtain ⟨a,aIn,rfl⟩ := vertex_of_encode.mp live
  let ns := (neighboursIn G s a).toList.map Fin.val
  have nodup : ns.Nodup := (Finset.nodup_toList _).map Fin.val_injective
  have contained : ns ⊆ neighbours (encode G s) a.val := by
    intro y used
    obtain ⟨b,bIn,rfl⟩ := List.mem_map.mp used
    obtain ⟨bLive,link⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp bIn)
    exact mem_neighbours.mpr ⟨vertex_of_encode.mpr ⟨b,bLive,rfl⟩,
      (fun eq => link.ne (Fin.ext eq.symm)),(encode_link aIn bLive).mpr link⟩
  exact (large a aIn).trans (by simpa [ns] using List.Nodup.length_le_of_subset nodup contained)

private theorem encode_negative {n q k : Nat} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)}
    (enough : k ≤ q) (bad : ¬ ∃ p : Fin n → Fin q, ProperWith G s p) :
    ¬ ColourApexFold.Colourable (encode G s) k := by
  rintro ⟨p,proper⟩
  let fill : Fin n → Fin q := fun v => Fin.castLE enough (p v.val)
  apply bad
  refine ⟨fill,?_⟩
  intro a ha b hb link same
  have diff := proper a.val (vertex_of_encode.mpr ⟨a,ha,rfl⟩)
    b.val (vertex_of_encode.mpr ⟨b,hb,rfl⟩) ((encode_link ha hb).mpr link)
  exact diff (Fin.ext (congrArg (@Fin.val q) same))

private theorem encode_critical {n q : Nat} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)} (positive : 0 < q)
    (blocked : ¬ ∃ p : Fin n → Fin q, ProperWith G s p)
    (minimal : ∀ t ⊂ s, ∃ p : Fin n → Fin q, ProperWith G t p) :
    ColourApexFold.VertexCritical (encode G s) q := by
  classical
  refine ⟨encode_negative le_rfl blocked,?_⟩
  rintro r _ ⟨v,live,missing⟩
  obtain ⟨x,hx,rfl⟩ := vertex_of_encode.mp live
  let kept := s.filter fun a => a.val ∈ r
  have strict : kept ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩
    intro eq
    have restored : x ∈ kept := eq.symm ▸ hx
    change x ∈ s.filter (fun a : Fin n => a.val ∈ r) at restored
    exact missing (Finset.mem_filter.mp restored).2
  obtain ⟨p,proper⟩ := minimal kept strict
  let paint (i : Nat) : Fin q := if hi : i < n then p ⟨i,hi⟩ else ⟨0,positive⟩
  refine ⟨paint,?_⟩
  intro u hu v hv link
  have source := (ColourApexFold.induced_adjacent hu hv).symm.trans link
  obtain ⟨a,b,aS,bS,near,rfl,rfl⟩ := adjacency_of_encode.mp source
  have first : a ∈ kept := Finset.mem_filter.mpr ⟨aS,hu⟩
  have second : b ∈ kept := Finset.mem_filter.mpr ⟨bS,hv⟩
  simpa [paint,a.isLt,b.isLt] using proper a first b second near

private theorem walk_support_live {G : SimpleGraph Nat} {alive : Set Nat}
    (edgesLive : ∀ {u v}, G.Adj u v → u ∈ alive ∧ v ∈ alive) {a b : Nat}
    (w : G.Walk a b) (first : a ∈ alive) : ∀ x ∈ w.support,x ∈ alive := by
  induction w with
  | nil =>
    intro x used
    obtain rfl := List.mem_singleton.mp used
    exact first
  | cons edge rest ih =>
    intro x used
    rcases List.mem_cons.mp used with rfl | more
    · exact first
    · exact ih (edgesLive edge).2 _ more

private theorem encode_long {n : Nat} {G : SimpleGraph (Fin n)} {s t : Finset (Fin n)} (within : s ⊆ t)
    (long : ∀ x (w : (G.induce (↑t : Set (Fin n))).Walk x x), w.IsCycle → 20 < w.length) :
    LongCycles (asSimple (encode G s) (encode_loopless G s)) 20 := by
  classical
  let natGraph := StarHorn.Probe.Joint.LocalPositions.Sparse.asSimple (encode G s) (encode_loopless G s)
  let showName : (↑s : Set (Fin n)) → Nat := fun x => x.val.val
  have injective : Function.Injective showName := fun _ _ eq => Subtype.ext (Fin.ext eq)
  let alive := Set.range showName
  let back : alive ≃ (↑s : Set (Fin n)) := (Equiv.ofInjective showName injective).symm
  have backName (x : alive) : (back x).val.val = x.val :=
    congrArg Subtype.val ((Equiv.ofInjective showName injective).apply_symm_apply x)
  let emb : natGraph.induce alive ↪g G.induce (↑t : Set (Fin n)) := {
    toEmbedding := ⟨fun x => ⟨(back x).val,within (back x).property⟩,fun x y equal =>
      back.injective (Subtype.ext (congrArg (fun z : (↑t : Set (Fin n)) => z.val) equal))⟩
    map_rel_iff' := by
      intro x y
      change G.Adj (back x).val (back y).val ↔ adjacent (encode G s) x.val y.val = true
      rw [← backName x,← backName y]
      exact (encode_link (back x).property (back y).property).symm }
  have edgesLive {u v : Nat} (link : natGraph.Adj u v) : u ∈ alive ∧ v ∈ alive := by
    obtain ⟨a,b,aIn,bIn,_,left,right⟩ := adjacency_of_encode.mp link
    exact ⟨⟨⟨a,aIn⟩,left⟩,⟨⟨b,bIn⟩,right⟩⟩
  intro x w cycle
  have root : x ∈ alive := by
    cases w with
    | nil => exact (SimpleGraph.Walk.not_isCycle_nil cycle).elim
    | cons edge rest => exact (edgesLive edge).1
  have support := walk_support_live edgesLive w root
  let lifted := w.induce alive support
  have preserved : lifted.IsCycle := by
    let inclusion := SimpleGraph.Embedding.induce (G := natGraph) alive
    have mapped : (lifted.map inclusion.toHom).IsCycle := by
      simpa [lifted,inclusion] using cycle
    exact (SimpleGraph.Walk.isCycle_map_iff_of_injective inclusion.injective).mp mapped
  have bound := long _ (lifted.map emb.toHom) (preserved.map emb.injective)
  simpa [lifted] using bound

/-- Choose a vertex-critical graph with a palette large enough to enforce the required degree. -/
theorem exists_vertex_critical_high_girth (cap q : Nat) (bound : cap+3 ≤ q) :
    ∃ (g : ColourGraph) (loopless : Loopless g), Scoped g ∧ g.1.Nodup ∧
      StarHorn.Probe.ShortCycles.LargeDegree g cap ∧ LongCycles (asSimple g loopless) 20 ∧
      ColourApexFold.VertexCritical g q := by
  obtain ⟨n,k,G,big,independent,long⟩ := exists_long_cycles_with_small_independent_sets q
  have needs := many_colours_required (q := q) big independent
  obtain ⟨s,within,bad,minimal⟩ := critical_subset G (remaining G) needs
  let g := encode G s
  have loopless : Loopless g := encode_loopless G s
  have unique : g.1.Nodup := (Finset.nodup_toList s).map Fin.val_injective
  have degree := critical_min_degree bad minimal
  exact ⟨g,loopless,encode_scope G s,unique,encode_degree (fun x h => bound.trans (degree x h)),
    encode_long within long,encode_critical (by omega) bad minimal⟩

/-- Every fixed cap has an unsatisfiable width-at-most-three input left undecided by this entrance. -/
theorem exists_unsat_pending (cap : Nat) :
    ∃ f : CNF Nat, (∀ r ∈ f,r.length ≤ 3) ∧ ¬ f.Satisfiable ∧
      StarHorn.Probe.Joint.EdgeClosure.Saturation.solveCNF cap f = none := by
  obtain ⟨g,loopless,scope,_,degree,long,critical⟩ := exists_vertex_critical_high_girth cap (cap+3) le_rfl
  have negative : ¬ ColourApexFold.Colourable g 3 := by
    rintro ⟨p,proper⟩
    apply critical.1
    refine ⟨fun v => Fin.castLE (by omega : 3 ≤ cap+3) (p v),?_⟩
    intro u hu v hv link same
    exact proper u hu v hv link (Fin.ext (congrArg (@Fin.val (cap+3)) same))
  have witness := StarHorn.Probe.Joint.LocalPositions.Sparse.long_cycles_uncolourable_example
    scope loopless degree long negative
  exact ⟨rawColourQuery g,raw_colour_width g,witness⟩

#print axioms expected_short_copies
#print axioms independent_probability
#print axioms sample_with_few_short_cycles
#print axioms remaining_large
#print axioms remaining_long_cycles
#print axioms exists_long_cycles_with_small_independent_sets
#print axioms critical_subset
#print axioms encode_long
#print axioms exists_vertex_critical_high_girth
#print axioms exists_unsat_pending

end

end CanonicalResidual.HighGirthAlteration
