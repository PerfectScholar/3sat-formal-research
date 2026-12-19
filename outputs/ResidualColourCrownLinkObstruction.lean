import ResidualColourCrownLinkFrame
import ResidualColourCrownSaturationLayers

namespace CanonicalResidual.ColourApexFold.CrownLinkFrame

open CrownFrame (frame roots stem tip center_live stem_live tip_live)
open CrownLift (lift code WithoutIsolates live_code live_form edge_code adjacent_code lift_scoped)
open CrownRecovery (neighbours degree mem_neighbours neighbours_unique minimum mem_minimum lift_degree)

set_option maxHeartbeats 570000

private theorem roots_cases {g : Graph} {r : Nat} (h : r ∈ roots g) :
    r = 0 ∨ r = 1 ∨ ∃ u ∈ g.1,r = u+2 := by
  simp only [roots,List.mem_cons,List.mem_map] at h
  exact h.imp id (fun h => h.imp id (fun ⟨u,hu,eq⟩ => ⟨u,hu,eq.symm⟩))

private theorem exactly_two {g : Graph} {v a b : Nat} (apart : a ≠ b)
    (exact_ : ∀ x,x ∈ neighbours g v ↔ x = a ∨ x = b) : degree g v = 2 := by
  have nd : ([a,b] : List Nat).Nodup := by simp [apart]
  have upper := (neighbours_unique g v).length_le_of_subset
    (fun x h => List.mem_pair.mpr ((exact_ x).mp h))
  have lower := nd.length_le_of_subset (fun x h => (exact_ x).mpr (List.mem_pair.mp h))
  exact Nat.le_antisymm upper lower

private theorem witnessed_two {g : Graph} {v a b : Nat} (apart : a ≠ b)
    (ha : a ∈ g.1) (hb : b ∈ g.1) (nearA : adjacent g v a = true) (nearB : adjacent g v b = true) :
    2 ≤ degree g v := by
  have nd : ([a,b] : List Nat).Nodup := by simp [apart]
  exact nd.length_le_of_subset (fun x used => (List.mem_pair.mp used).elim
    (fun eq => eq.symm ▸ mem_neighbours.mpr ⟨ha,nearA⟩)
    (fun eq => eq.symm ▸ mem_neighbours.mpr ⟨hb,nearB⟩))

theorem degree_stem {g : Graph} {r : Nat} (hr : r ∈ roots g) : degree (linked g) (stem r) = 2 := by
  apply exactly_two (show 0 ≠ tip r by unfold tip; omega)
  intro v
  rw [mem_neighbours,stem_neighbours]
  exact ⟨fun h => h.2.2,fun h => ⟨h.elim (fun eq => eq.symm ▸ center_live g) (fun eq => eq.symm ▸ tip_live hr),hr,h⟩⟩

theorem degree_first_tip (g : Graph) : degree (linked g) (tip 0) = 2 := by
  apply exactly_two (show stem 0 ≠ tip 1 by decide)
  intro v
  rw [mem_neighbours]
  constructor
  · exact fun ⟨live,near⟩ => (first_tip_neighbours live).mp near
  · intro h
    have live : v ∈ (linked g).1 := h.elim
      (fun eq => eq.symm ▸ stem_live (g := g) List.mem_cons_self)
      (fun eq => eq.symm ▸ tip_live (g := g) (List.mem_cons_of_mem _ List.mem_cons_self))
    exact ⟨live,(first_tip_neighbours live).mpr h⟩

theorem degree_second_tip (g : Graph) : degree (linked g) (tip 1) = 2 := by
  apply exactly_two (show stem 1 ≠ tip 0 by decide)
  intro v
  rw [mem_neighbours]
  constructor
  · exact fun ⟨live,near⟩ => (second_tip_neighbours live).mp near
  · intro h
    have live : v ∈ (linked g).1 := h.elim
      (fun eq => eq.symm ▸ stem_live (g := g) (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun eq => eq.symm ▸ tip_live (g := g) List.mem_cons_self)
    exact ⟨live,(second_tip_neighbours live).mpr h⟩

theorem linked_degree_floor {g : Graph} (without : WithoutIsolates g) {v : Nat} (hv : v ∈ (linked g).1) :
    2 ≤ degree (linked g) v := by
  rcases CrownFrame.vertex_form.mp hv with rfl | ⟨r,hr,rfl | rfl⟩
  · have first : 0 ∈ roots g := List.mem_cons_self
    have second : 1 ∈ roots g := List.mem_cons_of_mem _ List.mem_cons_self
    exact witnessed_two (show stem 0 ≠ stem 1 by decide) (stem_live first) (stem_live second)
      (center_neighbours.mpr ⟨0,first,rfl⟩) (center_neighbours.mpr ⟨1,second,rfl⟩)
  · exact (degree_stem hr).ge
  · rcases roots_cases hr with rfl | rfl | ⟨u,hu,rfl⟩
    · exact (degree_first_tip g).ge
    · exact (degree_second_tip g).ge
    · obtain ⟨w,hw,edge⟩ := without u hu
      have rootW := CrownFrame.root_in hw
      have toStem := (adjacent_symm ..).trans (stem_neighbours.mpr ⟨hr,.inr rfl⟩)
      have toTip := original_adjacency (CrownFrame.tips_adjacent.mpr ⟨u,w,rfl,rfl,edge⟩)
      exact witnessed_two (by unfold stem tip; omega) (stem_live hr) (tip_live rootW) toStem toTip

theorem degree_two_lifts_minimum {g : Graph} (without : WithoutIsolates g) {t v i : Nat}
    (hi : i < t) (hv : v ∈ (linked g).1) (size : degree (linked g) v = 2) :
    code v i ∈ minimum (lift t (linked g)) := by
  apply mem_minimum.mpr
  refine ⟨live_code hv hi,?_⟩
  intro x hx
  obtain ⟨u,hu,j,hj,rfl⟩ := live_form.mp hx
  rw [lift_degree _ hi,lift_degree _ hj,size]
  exact Nat.mul_le_mul_left _ (linked_degree_floor without hu)

theorem link_lift_minimum_closed {g : Graph} (without : WithoutIsolates g) {t : Nat} (many : 1 < t) :
    let out := lift t (linked g)
    let fixedEdge := (code (tip 0) 0,code (tip 1) 1)
    fixedEdge ∈ out.2 ∧
      fixedEdge.1 ∈ minimum out ∧ fixedEdge.2 ∈ minimum out ∧
      (∀ v ∈ out.1,adjacent out fixedEdge.1 v = true → v ∈ minimum out) ∧
      (∀ v ∈ out.1,adjacent out fixedEdge.2 v = true → v ∈ minimum out) := by
  let out := lift t (linked g)
  have hi : 0 < t := by omega
  have firstRoot : 0 ∈ roots g := List.mem_cons_self
  have secondRoot : 1 ∈ roots g := List.mem_cons_of_mem _ List.mem_cons_self
  refine ⟨edge_code.mpr ⟨List.mem_cons_self,hi,many,by decide⟩,
    degree_two_lifts_minimum without hi (tip_live firstRoot) (degree_first_tip g),
    degree_two_lifts_minimum without many (tip_live secondRoot) (degree_second_tip g),?_,?_⟩
  · intro v hv edge
    obtain ⟨u,hu,j,hj,rfl⟩ := live_form.mp hv
    have old := ((adjacent_code (g := linked g) (u := tip 0) (v := u) hi hj).mp edge).1
    rcases (first_tip_neighbours hu).mp old with rfl | rfl
    · exact degree_two_lifts_minimum without hj hu (degree_stem firstRoot)
    · exact degree_two_lifts_minimum without hj hu (degree_second_tip g)
  · intro v hv edge
    obtain ⟨u,hu,j,hj,rfl⟩ := live_form.mp hv
    have old := ((adjacent_code (g := linked g) (u := tip 1) (v := u) many hj).mp edge).1
    rcases (second_tip_neighbours hu).mp old with rfl | rfl
    · exact degree_two_lifts_minimum without hj hu (degree_stem secondRoot)
    · exact degree_two_lifts_minimum without hj hu (degree_first_tip g)

end CanonicalResidual.ColourApexFold.CrownLinkFrame

namespace CanonicalResidual.ColourApexFold.CrownAdmission

open CrownRecovery (minimum layout)

set_option maxHeartbeats 430000

private theorem closed_min_vertex_not_stem {g : Graph} {v : Nat}
    (closed_ : ∀ w ∈ g.1,adjacent g v w = true → w ∈ minimum g) :
    v ∉ (layout g).2 := by
  intro seen
  change v ∈ CrownRecovery.expand g (CrownRecovery.findHub g (minimum g)) at seen
  obtain ⟨_,hub,hubUsed,edge⟩ := CrownRecovery.mem_expand.mp seen
  obtain ⟨reachable,missed⟩ := List.mem_filter.mp hubUsed
  have live := (CrownRecovery.mem_expand.mp reachable).1
  have off : hub ∉ minimum g := by simpa using missed
  exact off (closed_ hub live ((adjacent_symm ..).trans edge))

private theorem minimum_not_core {g : Graph} {v : Nat} (used : v ∈ minimum g) :
    v ∉ (layout g).1 := by
  intro yes
  have filters := (List.mem_filter.mp yes).2
  have absent := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp filters).1).1
  simp [used] at absent

theorem closed_min_edge_rejects {g : Graph} (unique : g.1.Nodup) (scope : PairQuotient.ScopedEdges g)
    {e : Edge} (edge : e ∈ g.2) (first : e.1 ∈ minimum g)
    (c₁ : ∀ v ∈ g.1,adjacent g e.1 v = true → v ∈ minimum g)
    (c₂ : ∀ v ∈ g.1,adjacent g e.2 v = true → v ∈ minimum g) :
    tryShrink g = none := by
  let p := Plan.make g
  have reject : check p.prepare = false := Bool.eq_false_iff.mpr (by
    intro yes
    have ready := (check_exact p).mp yes
    rcases Plan.edge_ok_exact.mp (ready.edges e edge) with both | leading | trailing
    · exact minimum_not_core first both.1
    · exact closed_min_vertex_not_stem c₁ leading.1
    · exact closed_min_vertex_not_stem c₂ trailing.1)
  unfold tryShrink
  rw [prepare_identity unique scope]
  change (if check p.prepare && decide (p.output.1.length < g.1.length) then some p.output else none) = none
  simp [reject]

theorem linked_lift_rejects {g : Graph} (scope : PairQuotient.ScopedEdges g)
    (without : CrownLift.WithoutIsolates g) {t : Nat} (many : 1 < t) :
    tryShrink (CrownLift.lift t (CrownLinkFrame.linked g)) = none := by
  obtain ⟨used,first,_,c₁,c₂⟩ := CrownLinkFrame.link_lift_minimum_closed without many
  exact closed_min_edge_rejects (List.nodup_dedup _) (CrownLift.lift_scoped (CrownLinkFrame.linked_scoped scope) t)
    used first c₁ c₂

theorem no_step_saturate {g : Graph} (unique : g.1.Nodup) (scope : PairQuotient.ScopedEdges g)
    (reject : tryShrink g = none) : saturate g = g := by
  let first := (g,false)
  let done := (g,true)
  have same : CutFactor.prepare g = g := prepare_identity unique scope
  have enter : tick first = done := by simp [tick,first,done,reject]
  have repeats (n : Nat) : tick^[n] done = done := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [tick,done]
  unfold saturate traceEnd
  rw [same]
  change (tick^[(Nat.log 4 g.1.length+1)+1] first).1 = g
  rw [Function.iterate_succ_apply,enter,repeats]

end CanonicalResidual.ColourApexFold.CrownAdmission
