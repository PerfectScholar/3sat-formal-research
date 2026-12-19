import ResidualGuardedParityDelayedSyndromeCNFPrivateWitnessUniform

/-! Exact one-variable projection and boundary obstructions to deleting coupled NAE variables. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)
open NAE (Hypergraph ThreeUniform LargeUnions Mixed Coloring)

def incident (edges : Hypergraph) (inside : Finset Nat) : Hypergraph :=
  edges.filter fun e => (e ∩ inside).Nonempty

def Projects (edges : Hypergraph) (inside : Finset Nat) (a : Assignment) : Prop :=
  ∃ b : Assignment, (∀ v ∉ inside, b v = a v) ∧ Coloring (incident edges inside) b

def Forced (edges : Hypergraph) (x : Nat) (a : Assignment) (color : Bool) : Prop :=
  ∃ e ∈ edges, x ∈ e ∧ ∀ v ∈ e.erase x, a v = color

private theorem incident_member {edges : Hypergraph} {inside e : Finset Nat} {v : Nat}
    (he : e ∈ edges) (hv : v ∈ e) (inBlock : v ∈ inside) : e ∈ incident edges inside :=
  Finset.mem_filter.mpr ⟨he,v,Finset.mem_inter.mpr ⟨hv,inBlock⟩⟩

private theorem not_mixed_of_constant {e : Finset Nat} {a : Assignment} {c : Bool}
    (same : ∀ v ∈ e, a v = c) : ¬ Mixed e a := by
  rintro ⟨p,hp,q,hq,yes,no⟩
  have impossible := yes.symm.trans ((same p hp).trans ((same q hq).symm.trans no))
  cases impossible

private theorem must_flip {e : Finset Nat} {a : Assignment} {x : Nat} {c : Bool}
    (rest : ∀ v ∈ e.erase x, a v = c) (mixed : Mixed e a) : a x ≠ c := by
  intro same
  apply not_mixed_of_constant (e := e) (a := a) (c := c) ?_ mixed
  intro v hv
  by_cases eq : v = x
  · exact eq ▸ same
  · exact rest v (Finset.mem_erase.mpr ⟨eq,hv⟩)

private theorem mixed_update {e : Finset Nat} {a : Assignment} {x : Nat} {bit : Bool}
    (inside : x ∈ e) {v : Nat} (other : v ∈ e.erase x) (different : a v ≠ bit) :
    Mixed e (Function.update a x bit) := by
  obtain ⟨apart,hv⟩ := Finset.mem_erase.mp other
  cases bit with
  | false =>
    exact ⟨v,hv,x,inside,by rw [Function.update_of_ne apart]; exact Bool.eq_true_of_not_eq_false different,
      Function.update_self ..⟩
  | true =>
    exact ⟨x,inside,v,hv,Function.update_self ..,by rw [Function.update_of_ne apart]; exact Bool.eq_false_of_not_eq_true different⟩

theorem projects_singleton_iff (edges : Hypergraph) (x : Nat) (a : Assignment) :
    Projects edges {x} a ↔ ¬ (Forced edges x a false ∧ Forced edges x a true) := by
  constructor
  · rintro ⟨b,agrees,colors⟩ ⟨⟨e,he,hx,first⟩,q,hq,xq,second⟩
    have firstDemand : b x ≠ false := must_flip
      (fun v hv => (agrees v (by simpa using (Finset.mem_erase.mp hv).1)).trans (first v hv))
      (colors e (incident_member he hx (Finset.mem_singleton_self x)))
    have secondDemand : b x ≠ true := must_flip
      (fun v hv => (agrees v (by simpa using (Finset.mem_erase.mp hv).1)).trans (second v hv))
      (colors q (incident_member hq xq (Finset.mem_singleton_self x)))
    cases bit : b x
    · exact firstDemand bit
    · exact secondDemand bit
  · intro compatible
    have build (bit : Bool) (notForced : ¬ Forced edges x a bit) : Projects edges {x} a := by
      refine ⟨Function.update a x bit,fun v hv => Function.update_of_ne (by simpa using hv) bit a,?_⟩
      intro e he
      obtain ⟨source,v,shared⟩ := Finset.mem_filter.mp he
      obtain ⟨inside,eq⟩ := Finset.mem_inter.mp shared
      obtain rfl := Finset.mem_singleton.mp eq
      have different : ∃ w ∈ e.erase v, a w ≠ bit := by
        by_contra no
        apply notForced
        exact ⟨e,source,inside,fun w hw => by
          by_contra differs
          exact no ⟨w,hw,differs⟩⟩
      obtain ⟨w,hw,h⟩ := different
      exact mixed_update inside hw h
    by_cases low : Forced edges x a false
    · exact build true (fun high => compatible ⟨low,high⟩)
    · exact build false low

private theorem outside_of_solo {e inside : Finset Nat} {x v : Nat}
    (solo : e ∩ inside ⊆ {x}) (hv : v ∈ e.erase x) : v ∉ inside := by
  intro live
  obtain ⟨apart,occurred⟩ := Finset.mem_erase.mp hv
  exact apart (Finset.mem_singleton.mp (solo (Finset.mem_inter.mpr ⟨occurred,live⟩)))

theorem excludes_two_solo_edges {edges : Hypergraph} {inside p q : Finset Nat} {x : Nat}
    (xIn : x ∈ inside) (hp : p ∈ edges) (hq : q ∈ edges)
    (px : x ∈ p) (qx : x ∈ q) (pSolo : p ∩ inside ⊆ {x}) (qSolo : q ∩ inside ⊆ {x})
    (separate : Disjoint (p.erase x) (q.erase x)) : ∃ a, ¬ Projects edges inside a := by
  let env : Assignment := fun v => decide (v ∈ q.erase x)
  refine ⟨env,?_⟩
  rintro ⟨b,agrees,colors⟩
  have low : b x ≠ false := must_flip (fun v hv => (agrees v (outside_of_solo pSolo hv)).trans (by
    have notQ : v ∉ q.erase x := fun h => Finset.disjoint_left.mp separate hv h
    exact decide_eq_false notQ))
    (colors p (incident_member hp px xIn))
  have high : b x ≠ true := must_flip (fun v hv => (agrees v (outside_of_solo qSolo hv)).trans
    (decide_eq_true hv)) (colors q (incident_member hq qx xIn))
  cases bit : b x
  · exact low bit
  · exact high bit

theorem excludes_edge_with_solo_support {edges : Hypergraph} {inside e : Finset Nat}
    (he : e ∈ edges) (hit : (e ∩ inside).Nonempty)
    (supports : ∀ v ∈ e ∩ inside, ∃ p ∈ edges, v ∈ p ∧ p ∩ inside ⊆ {v} ∧ p ∩ e ⊆ {v}) :
    ∃ a, ¬ Projects edges inside a := by
  let env : Assignment := fun v => decide (v ∈ e)
  refine ⟨env,?_⟩
  rintro ⟨b,agrees,colors⟩
  obtain ⟨x,hx⟩ := hit
  obtain ⟨xe,xIn⟩ := Finset.mem_inter.mp hx
  apply not_mixed_of_constant (c := true) ?_ (colors e (incident_member he xe xIn))
  intro v hv
  by_cases inBlock : v ∈ inside
  · obtain ⟨p,hp,pv,solo,apart⟩ := supports v (Finset.mem_inter.mpr ⟨hv,inBlock⟩)
    apply Bool.eq_true_of_not_eq_false
    apply must_flip ?_ (colors p (incident_member hp pv inBlock))
    intro w hw
    exact (agrees w (outside_of_solo solo hw)).trans (by simp [env,outside_of_solo apart hw])
  · exact (agrees v inBlock).trans (by simp [env,hv])

private theorem overlap_only {p q : Finset Nat} {x : Nat}
    (px : x ∈ p) (qx : x ∈ q) (small : (p ∩ q).card ≤ 1) : p ∩ q ⊆ {x} := by
  have eq : ({x} : Finset Nat) = p ∩ q :=
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨px,qx⟩))
      (by simpa using small)
  exact eq.ge

private theorem active_overlap_only {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 2) {p q : Finset Nat} (hp : p ∈ edges) (hq : q ∈ edges)
    (apart : p ≠ q) {x : Nat} (px : x ∈ p) (qx : x ∈ q) : p ∩ q ⊆ {x} :=
  overlap_only px qx (NAE.overlap_small size expand hp hq apart)

theorem nae_singleton_projects_not_total {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 2) (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) {x : Nat}
    (used : ∃ e ∈ edges, x ∈ e) : ∃ a, ¬ Projects edges {x} a := by
  obtain ⟨p,hp,q,hq,apart,px,qx⟩ := PrivateWitness.two_incident_edges size bad minimal used
  have separate : Disjoint (p.erase x) (q.erase x) := by
    apply Finset.disjoint_left.mpr
    intro v vp vq
    obtain ⟨off,inP⟩ := Finset.mem_erase.mp vp
    exact off (Finset.mem_singleton.mp (active_overlap_only size expand hp hq apart px qx
      (Finset.mem_inter.mpr ⟨inP,(Finset.mem_erase.mp vq).2⟩)))
  exact excludes_two_solo_edges (Finset.mem_singleton_self x) hp hq px qx
    Finset.inter_subset_right Finset.inter_subset_right separate

theorem nae_pair_projects_not_total {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 2) (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) {x y : Nat}
    (liveX : ∃ e ∈ edges, x ∈ e) :
    ∃ a, ¬ Projects edges ({x,y} : Finset Nat) a := by
  have solo (p : Finset Nat) (notY : y ∉ p) : p ∩ ({x,y} : Finset Nat) ⊆ {x} := by
    intro v hv
    obtain ⟨inside,member⟩ := Finset.mem_inter.mp hv
    rcases Finset.mem_insert.mp member with rfl | later
    · exact Finset.mem_singleton_self _
    · obtain rfl := Finset.mem_singleton.mp later
      exact (notY inside).elim
  by_cases together : ∃ e ∈ edges, x ∈ e ∧ y ∈ e
  · obtain ⟨e,he,ex,ey⟩ := together
    apply excludes_edge_with_solo_support he ⟨x,Finset.mem_inter.mpr ⟨ex,Finset.mem_insert_self ..⟩⟩
    intro v hv
    obtain ⟨inE,inBlock⟩ := Finset.mem_inter.mp hv
    obtain ⟨p,hp,q,hq,apart,pv,qv⟩ :=
      PrivateWitness.two_incident_edges size bad minimal ⟨e,he,inE⟩
    have other : ∃ p ∈ edges, p ≠ e ∧ v ∈ p := by
      by_cases same : p = e
      · exact ⟨q,hq,fun eq => apart (same.trans eq.symm),qv⟩
      · exact ⟨p,hp,same,pv⟩
    obtain ⟨other,ho,offE,vo⟩ := other
    have overlap := active_overlap_only size expand ho he offE vo inE
    have bothInside : ({x,y} : Finset Nat) ⊆ e := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | later
      · exact ex
      · obtain rfl := Finset.mem_singleton.mp later
        exact ey
    refine ⟨other,ho,vo,?_,overlap⟩
    intro w inBoth
    obtain ⟨inOther,inNames⟩ := Finset.mem_inter.mp inBoth
    exact overlap (Finset.mem_inter.mpr ⟨inOther,bothInside inNames⟩)
  · obtain ⟨p,hp,q,hq,apart,px,qx⟩ := PrivateWitness.two_incident_edges size bad minimal liveX
    have separate : Disjoint (p.erase x) (q.erase x) := by
      apply Finset.disjoint_left.mpr
      intro v vp vq
      obtain ⟨off,inP⟩ := Finset.mem_erase.mp vp
      exact off (Finset.mem_singleton.mp (active_overlap_only size expand hp hq apart px qx
        (Finset.mem_inter.mpr ⟨inP,(Finset.mem_erase.mp vq).2⟩)))
    exact excludes_two_solo_edges (Finset.mem_insert_self ..) hp hq px qx
      (solo p (fun hy => together ⟨p,hp,px,hy⟩)) (solo q (fun hy => together ⟨q,hq,qx,hy⟩)) separate

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.projects_singleton_iff
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.nae_pair_projects_not_total
