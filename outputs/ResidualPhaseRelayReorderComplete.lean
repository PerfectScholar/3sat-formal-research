import ResidualPhaseRelayReorder

namespace CanonicalResidual.ProjectionWidth.RelayReorder

open Cslib.Logic.PL
open BinaryAffine (Lit)
open RelayUnion (Arm Plan names internal boundary boundary_mem block)
open SharedRelay (touches touches_iff edge relay)

private def footprint (e : Arm) : List Nat := [e.1.1.1,e.1.2.1]

private theorem names_flat (p : Plan) : names p = p.flatMap footprint := by
  simp only [names,internal,List.map_flatMap]
  rfl

private theorem member_internal {p : Plan} {e : Arm} (he : e ∈ p) :
    e.1.1 ∈ internal p ∧ e.1.2 ∈ internal p :=
  ⟨List.mem_flatMap.mpr ⟨e,he,by simp⟩,List.mem_flatMap.mpr ⟨e,he,by simp⟩⟩

private theorem disjoint_or_eq {p : Plan}
    (paired : p.Pairwise fun e d => List.Disjoint (footprint e) (footprint d)) :
    ∀ e ∈ p, ∀ d ∈ p, e = d ∨ List.Disjoint (footprint e) (footprint d) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    intro e he d hd
    obtain ⟨apart,rest⟩ := List.pairwise_cons.mp paired
    rcases List.mem_cons.mp he with equal | eTail
    · subst e
      rcases List.mem_cons.mp hd with equal | dTail
      · subst d
        exact Or.inl rfl
      · exact Or.inr (apart _ dTail)
    · rcases List.mem_cons.mp hd with equal | dTail
      · subst d
        exact Or.inr (List.disjoint_left.mpr fun _ inE inHead => List.disjoint_left.mp (apart _ eTail) inHead inE)
      · exact ih rest e eTail d dTail

private theorem same_arm {p : Plan} (unique : (names p).Nodup) {e d : Arm}
    (he : e ∈ p) (hd : d ∈ p) {n : Nat} (left : n ∈ footprint e) (right : n ∈ footprint d) : e = d := by
  rw [names_flat] at unique
  rcases disjoint_or_eq (List.nodup_flatMap.mp unique).2 e he d hd with same | apart
  · exact same
  · exact (List.disjoint_left.mp apart left right).elim

private theorem different_ports {p : Plan} (unique : (names p).Nodup) {e : Arm} (he : e ∈ p) :
    e.1.1.1 ≠ e.1.2.1 := by
  rw [names_flat] at unique
  have noRepeat := (List.nodup_flatMap.mp unique).1 e he
  simpa [footprint] using noRepeat

private theorem flip_ne (l : Lit) : Unate.flip l ≠ l := by
  rcases l with ⟨n,s⟩
  cases s <;> simp [Unate.flip]

private theorem flip_injective {x y : Lit} (same : Unate.flip x = Unate.flip y) : x = y := by
  simpa only [BinaryAffine.flip_involutive] using congrArg Unate.flip same

private theorem flip_not_internal {p : Plan} (unique : (names p).Nodup) {l : Lit}
    (hl : l ∈ internal p) : Unate.flip l ∉ internal p := by
  intro flipped
  have injective := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst unique)).mp unique
  exact flip_ne l (injective _ flipped _ hl rfl)

private theorem flip_not_boundary {p : Plan} (separated : touches (names p) (boundary p) = false)
    {l : Lit} (hl : l ∈ internal p) {e : Arm} (he : e ∈ p) : Unate.flip l ∉ e.2 := by
  intro crossed
  exact Bool.false_ne_true (separated.symm.trans (touches_iff.mpr
    ⟨Unate.flip l,boundary_mem.mpr ⟨e,he,crossed⟩,List.mem_map_of_mem (f := Prod.fst) (a := l) hl⟩))

private theorem arc_mem {p : Plan} {e : Arm} (he : e ∈ p) : edge e.1 ∈ block p :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (f := edge ∘ Prod.fst) he))

private theorem relay_mem {p : Plan} {e : Arm} (he : e ∈ p) : relay e.2 e.1 ∈ block p :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem he))

private theorem opposite_row {p : Plan} (unique : (names p).Nodup)
    (separated : touches (names p) (boundary p) = false) {l : Lit} (hl : l ∈ internal p)
    {r : Clause Nat} (hr : r ∈ block p) (seen : Unate.flip l ∈ r) :
    ∃ e ∈ p, (e.1.1 = l ∧ r = edge e.1) ∨ (e.1.2 = l ∧ r = relay e.2 e.1) := by
  rcases List.mem_cons.mp hr with rfl | localRows
  · obtain ⟨e,he,same⟩ := List.mem_map.mp seen
    exact (flip_not_internal unique hl (same ▸ (member_internal he).1)).elim
  · rcases List.mem_append.mp localRows with arcs | terminals
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp arcs
      change Unate.flip l ∈ [Unate.flip e.1.1,e.1.2] at seen
      simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
      rcases seen with same | same
      · exact ⟨e,he,Or.inl ⟨flip_injective same.symm,rfl⟩⟩
      · exact (flip_not_internal unique hl (same.symm ▸ (member_internal he).2)).elim
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp terminals
      rcases List.mem_cons.mp seen with same | inTail
      · exact ⟨e,he,Or.inr ⟨flip_injective same.symm,rfl⟩⟩
      · exact (flip_not_boundary separated hl he inTail).elim

private theorem source_opposite {p : Plan} (unique : (names p).Nodup)
    (separated : touches (names p) (boundary p) = false) {e : Arm} (he : e ∈ p)
    {r : Clause Nat} (hr : r ∈ block p) (seen : Unate.flip e.1.1 ∈ r) : r = edge e.1 := by
  obtain ⟨d,hd,exactArc | exactRelay⟩ := opposite_row unique separated (member_internal he).1 hr seen
  · have same : e = d := same_arm unique he hd (n := e.1.1.1)
      (by simp [footprint]) (by simp [footprint,exactArc.1])
    exact same ▸ exactArc.2
  · have same : e = d := same_arm unique he hd (n := e.1.1.1)
      (by simp [footprint]) (by simp [footprint,exactRelay.1])
    subst d
    exact (different_ports unique he (congrArg Prod.fst exactRelay.1.symm)).elim

private theorem relay_opposite {p : Plan} (unique : (names p).Nodup)
    (separated : touches (names p) (boundary p) = false) {e : Arm} (he : e ∈ p)
    {r : Clause Nat} (hr : r ∈ block p) (seen : Unate.flip e.1.2 ∈ r) : r = relay e.2 e.1 := by
  obtain ⟨d,hd,exactArc | exactRelay⟩ := opposite_row unique separated (member_internal he).2 hr seen
  · have same : e = d := same_arm unique he hd (n := e.1.2.1)
      (by simp [footprint]) (by simp [footprint,exactArc.1])
    subst d
    exact (different_ports unique he (congrArg Prod.fst exactArc.1)).elim
  · have same : e = d := same_arm unique he hd (n := e.1.2.1)
      (by simp [footprint]) (by simp [footprint,exactRelay.1])
    exact same ▸ exactRelay.2

private theorem root_has_no_opposite {p : Plan} (unique : (names p).Nodup) {l : Lit}
    (hl : l ∈ internal p) : Unate.flip l ∉ root p := by
  intro seen
  obtain ⟨e,he,same⟩ := List.mem_map.mp seen
  exact flip_not_internal unique hl (same ▸ (member_internal he).1)

theorem block_no_alias {p : Plan} (unique : (names p).Nodup)
    (separated : touches (names p) (boundary p) = false) :
    ∀ r ∈ block p, ∀ s ∈ block p, r.Perm s → r = s := by
  intro r hr s hs perm
  rcases List.mem_cons.mp hr with rfl | localRows
  · rcases List.mem_cons.mp hs with rfl | otherRows
    · rfl
    · rcases List.mem_append.mp otherRows with arcs | terminals
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp arcs
        exact (root_has_no_opposite unique (member_internal he).1 (perm.mem_iff.mpr List.mem_cons_self)).elim
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp terminals
        exact (root_has_no_opposite unique (member_internal he).2 (perm.mem_iff.mpr List.mem_cons_self)).elim
  · rcases List.mem_append.mp localRows with arcs | terminals
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp arcs
      exact (source_opposite unique separated he hs (perm.mem_iff.mp List.mem_cons_self)).symm
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp terminals
      exact (relay_opposite unique separated he hs (perm.mem_iff.mp List.mem_cons_self)).symm

private theorem readTail_follows {f : CNF Nat} {p : Plan} (plan : IsolatedModulo f p)
    {l : Lit} (hl : l ∈ internal p) {c : Clause Nat} (hc : c ∈ block p) (tag : Unate.flip l ∈ c)
    (one : ∀ r ∈ block p, Unate.flip l ∈ r → r = c) :
    (readTail f l).Perm (c.filter fun k => k != Unate.flip l) := by
  unfold readTail
  cases found : f.find? (fun r => r.contains (Unate.flip l)) with
  | none =>
    obtain ⟨r,hr,perm⟩ := plan.present c hc
    have missed := List.find?_eq_none.mp found r hr
    rw [List.contains_iff_mem.mpr (perm.mem_iff.mpr tag)] at missed
    contradiction
  | some r =>
    have seen := List.contains_iff_mem.mp (List.find?_some (p := fun r : Clause Nat => r.contains (Unate.flip l)) found)
    obtain ⟨s,hs,perm⟩ := plan.covered r (List.mem_of_find?_eq_some found)
      (touches_iff.mpr ⟨Unate.flip l,seen,List.mem_map_of_mem (f := Prod.fst) (a := l) hl⟩)
    rw [one s hs (perm.mem_iff.mp seen)] at perm
    exact perm.filter _

theorem readArm_exact {f : CNF Nat} {p : Plan} (plan : IsolatedModulo f p) {e : Arm} (he : e ∈ p) :
    (readArm f e.1.1).1 = e.1 ∧ (readArm f e.1.1).2.Perm e.2 := by
  have first := readTail_follows plan (member_internal he).1 (arc_mem he) List.mem_cons_self
    (fun _ hr seen => source_opposite plan.unique plan.separated he hr seen)
  have noFlip : e.1.2 ≠ Unate.flip e.1.1 := by
    intro eq
    have address : (Unate.flip e.1.1).1 = e.1.2.1 := congrArg Prod.fst eq.symm
    exact different_ports plan.unique he address
  have singleton : (readTail f e.1.1).Perm [e.1.2] := by simpa [edge,noFlip] using first
  have source := List.perm_singleton.mp singleton
  have follow := readTail_follows plan (member_internal he).2 (relay_mem he) List.mem_cons_self
    (fun _ hr seen => relay_opposite plan.unique plan.separated he hr seen)
  have noOther : e.2.filter (fun k => k != Unate.flip e.1.2) = e.2 := by
    apply List.filter_eq_self.mpr
    intro k hk
    by_cases eq : k = Unate.flip e.1.2
    · exact (flip_not_boundary plan.separated (member_internal he).2 he (eq ▸ hk)).elim
    · simp [eq]
  rw [readArm,source]
  exact ⟨by cases e.1; rfl,by simpa [relay,noOther] using follow⟩

private theorem block_matches {p q : Plan} (roots : (root p).Perm (root q))
    (arms : ∀ e ∈ p, ∃ d ∈ q, e.1 = d.1 ∧ e.2.Perm d.2) :
    ∀ r ∈ block p, ∃ s ∈ block q, r.Perm s := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | localRows
  · exact ⟨root q,List.mem_cons_self,roots⟩
  · rcases List.mem_append.mp localRows with arcs | terminals
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp arcs
      obtain ⟨d,hd,ports,_⟩ := arms e he
      exact ⟨edge d.1,arc_mem hd,by change (edge e.1).Perm (edge d.1); rw [ports]⟩
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp terminals
      obtain ⟨d,hd,ports,tail⟩ := arms e he
      rw [ports]
      exact ⟨relay d.2 d.1,relay_mem hd,tail.cons _⟩

theorem candidate_isolated {f : CNF Nat} {p : Plan} (plan : IsolatedModulo f p)
    {r : Clause Nat} (rootOrder : r.Perm (root p)) : IsolatedModulo f (candidate f r) := by
  let q := candidate f r
  have order : q.Perm (p.map (fun e => readArm f e.1.1)) := by
    have mapped := rootOrder.map (readArm f)
    rw [root,List.map_map] at mapped
    exact mapped
  have roots : root q = r := by
    change root (candidate f r) = r
    rw [candidate,root,List.map_map]
    change List.map id r = r
    simp
  have forward : ∀ e ∈ p, ∃ d ∈ q, e.1 = d.1 ∧ e.2.Perm d.2 := by
    intro e he
    obtain ⟨ports,tail⟩ := readArm_exact plan he
    exact ⟨_,order.mem_iff.mpr (List.mem_map_of_mem he),ports.symm,tail.symm⟩
  have backward : ∀ d ∈ q, ∃ e ∈ p, d.1 = e.1 ∧ d.2.Perm e.2 := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (order.mem_iff.mp hd)
    exact ⟨e,he,readArm_exact plan he⟩
  have named : (names q).Perm (names p) := by
    rw [names_flat,names_flat]
    have same : (p.map fun e => readArm f e.1.1).flatMap footprint = p.flatMap footprint := by
      rw [List.flatMap_map]
      apply List.flatMap_congr
      intro e he
      simp only [footprint,(readArm_exact plan he).1]
    exact (order.flatMap_right footprint).trans (same ▸ List.Perm.refl _)
  have live : q ≠ [] := by
    intro empty
    exact plan.live (List.length_eq_zero_iff.mp (by simpa [empty] using order.length_eq.symm))
  have separated : touches (names q) (boundary q) = false := by
    apply Bool.eq_false_iff.mpr
    intro crosses
    obtain ⟨l,hl,tag⟩ := touches_iff.mp crosses
    obtain ⟨d,hd,has⟩ := boundary_mem.mp hl
    obtain ⟨e,he,_,tail⟩ := backward d hd
    exact Bool.false_ne_true (plan.separated.symm.trans (touches_iff.mpr
      ⟨l,boundary_mem.mpr ⟨e,he,tail.mem_iff.mp has⟩,named.mem_iff.mp tag⟩))
  refine ⟨live,named.nodup_iff.mpr plan.unique,separated,?_,?_⟩
  · intro s hs
    obtain ⟨t,ht,same⟩ := block_matches (roots ▸ rootOrder) backward s hs
    obtain ⟨row,inInput,perm⟩ := plan.present t ht
    exact ⟨row,inInput,perm.trans same.symm⟩
  · intro row inInput crosses
    obtain ⟨l,hl,tag⟩ := touches_iff.mp crosses
    obtain ⟨t,ht,perm⟩ := plan.covered row inInput (touches_iff.mpr ⟨l,hl,named.mem_iff.mp tag⟩)
    obtain ⟨s,hs,same⟩ := block_matches (roots ▸ rootOrder.symm) forward t ht
    exact ⟨s,hs,perm.trans same⟩

theorem candidate_ok {f : CNF Nat} {p : Plan} (plan : IsolatedModulo f p)
    (wide : ∀ row ∈ f, row.length ≤ 3) {r : Clause Nat} (rootOrder : r.Perm (root p)) : ok f r = true := by
  have recovered := candidate_isolated plan rootOrder
  exact RelayChain.isolated_admissible_on_three
    (align_isolated recovered (block_no_alias recovered.unique recovered.separated)) (align_width _ wide)

theorem finds_every_isolated_block {f : CNF Nat} {p : Plan} (plan : IsolatedModulo f p)
    (wide : ∀ row ∈ f, row.length ≤ 3) : pick f ≠ none := by
  intro missed
  obtain ⟨r,hr,perm⟩ := plan.present (root p) List.mem_cons_self
  have denied := List.find?_eq_none.mp missed r hr
  rw [candidate_ok plan wide perm] at denied
  contradiction

theorem sweep_width {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ sweep f, r.length ≤ 3 := by
  have loop (n : Nat) : ∀ r ∈ advance^[n] f, r.length ≤ 3 := by
    induction n with
    | zero => exact wide
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      cases h : pick (advance^[n] f) with
      | none => simpa only [advance,h,Option.elim_none] using ih
      | some r =>
        simpa only [advance,h,Option.elim_some] using contract_width (picked_ok h) ih
  exact loop _

theorem sweep_terminal (f : CNF Nat) : pick (sweep f) = none := by
  have loop (n : Nat) (g : CNF Nat) (enough : g.length ≤ n) : pick (advance^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      have empty : g = [] := List.length_eq_zero_iff.mp (by omega)
      simp [empty,pick]
    | succ n ih =>
      cases h : pick g with
      | none =>
        have steady : advance g = g := by simp [advance,h]
        rwa [Function.iterate_fixed steady]
      | some r =>
        have shorter : (advance g).length < g.length := advance_decreases (by simp [h])
        rw [Function.iterate_succ_apply]
        exact ih (advance g) (by omega)
  exact loop _ _ le_rfl

theorem sweep_eliminates_isolated {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 3) (p : Plan) :
    ¬ IsolatedModulo (sweep f) p :=
  fun plan => finds_every_isolated_block plan (sweep_width wide) (sweep_terminal f)

end CanonicalResidual.ProjectionWidth.RelayReorder

#print axioms CanonicalResidual.ProjectionWidth.RelayReorder.readArm_exact
#print axioms CanonicalResidual.ProjectionWidth.RelayReorder.finds_every_isolated_block
#print axioms CanonicalResidual.ProjectionWidth.RelayReorder.sweep_eliminates_isolated
