import ResidualProbeSharedSeedPairCoverComponentBandBankTight

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition

open Leaves.Closure.Joint.Neighborhood
open DoubleCover (lifted leftCopy rightCopy packed leftSet rightSet)
open Pivot (Exact)

theorem bipartite_double_cost {g : Edges} {n : Nat} (bip : Bipartite g) (best : Exact g n) :
    Exact (lifted g) (2*n) := by
  obtain ⟨color,proper⟩ := bip
  obtain ⟨s,inside,hit,count⟩ := best.1
  have upper : edgeCover (lifted g) (packed s s) :=
    DoubleCover.packed_cover.mpr fun e he => ⟨hit e he,(hit e he).symm⟩
  refine ⟨⟨packed s s,DoubleCover.Tie.tight_copies inside inside,upper,by
    rw [DoubleCover.packed_card,count]; omega⟩,?_⟩
  intro t cover
  let left := leftSet g t
  let right := rightSet g t
  let A := (left.filter (fun v => color v = true)) ∪ (right.filter (fun v => color v ≠ true))
  let B := (right.filter (fun v => color v = true)) ∪ (left.filter (fun v => color v ≠ true))
  have included : packed left right ⊆ t := by
    intro v found
    simp only [packed,Finset.mem_union,Finset.mem_image] at found
    rcases found with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
    · exact (Finset.mem_filter.mp hx).2
    · exact (Finset.mem_filter.mp hx).2
  have constrained : edgeCover (lifted g) (packed left right) := by
    intro f hf
    obtain ⟨v,hv,places⟩ := DoubleCover.lifted_name (vertices_iff.mpr ⟨f,hf,.inl rfl⟩)
    obtain ⟨w,hw,other⟩ := DoubleCover.lifted_name (vertices_iff.mpr ⟨f,hf,.inr rfl⟩)
    have accept {z x : Nat} (active : x ∈ vertices g) (named : z = leftCopy x ∨ z = rightCopy x)
        (selected : z ∈ t) : z ∈ packed left right := by
      rcases named with rfl | rfl
      · exact DoubleCover.left_mem.mpr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr active,selected⟩)
      · exact DoubleCover.right_mem.mpr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr active,selected⟩)
    exact (cover f hf).imp (accept hv places) (accept hw other)
  have hitBoth (e : Nat × Nat) (he : e ∈ g) : (e.1 ∈ A ∨ e.2 ∈ A) ∧ (e.1 ∈ B ∨ e.2 ∈ B) := by
    obtain ⟨forward,reverse⟩ := DoubleCover.packed_cover.mp constrained e he
    have different := proper e he
    cases c₁ : color e.1 <;> cases c₂ : color e.2
    · exact (different (c₁.trans c₂.symm)).elim
    · refine ⟨reverse.symm.imp ?_ ?_,forward.imp ?_ ?_⟩ <;>
        intro selected <;> simp [A,B,c₁,c₂,selected]
    · refine ⟨forward.imp ?_ ?_,reverse.symm.imp ?_ ?_⟩ <;>
        intro selected <;> simp [A,B,c₁,c₂,selected]
    · exact (different (c₁.trans c₂.symm)).elim
  have sizeA := best.2 A (fun e he => (hitBoth e he).1)
  have sizeB := best.2 B (fun e he => (hitBoth e he).2)
  have disjoint (a b : Finset Nat) :
      Disjoint (a.filter (fun v => color v = true)) (b.filter (fun v => color v ≠ true)) :=
    Finset.disjoint_left.mpr (fun _ h j => (Finset.mem_filter.mp j).2 (Finset.mem_filter.mp h).2)
  have sumA : A.card = (left.filter (fun v => color v = true)).card +
      (right.filter (fun v => color v ≠ true)).card := Finset.card_union_of_disjoint (disjoint left right)
  have sumB : B.card = (right.filter (fun v => color v = true)).card +
      (left.filter (fun v => color v ≠ true)).card := Finset.card_union_of_disjoint (disjoint right left)
  have partL := Finset.card_filter_add_card_filter_not (s := left) (fun v => color v = true)
  have partR := Finset.card_filter_add_card_filter_not (s := right) (fun v => color v = true)
  have bound := Finset.card_le_card included
  rw [DoubleCover.packed_card] at bound
  simp only [ne_eq] at sumA sumB
  omega

private theorem lifted_subset {g h : Edges} (sub : g ⊆ h) : lifted g ⊆ lifted h := by
  intro f used
  obtain ⟨e,he,side⟩ := List.mem_flatMap.mp used
  exact List.mem_flatMap.mpr ⟨e,sub he,side⟩

private theorem lifted_disjoint {g h : Edges}
    (disjoint : Disjoint (vertices g).toFinset (vertices h).toFinset) :
    Disjoint (vertices (lifted g)).toFinset (vertices (lifted h)).toFinset := by
  apply Finset.disjoint_left.mpr
  intro x u v
  obtain ⟨a,ha,left⟩ := DoubleCover.lifted_name (List.mem_toFinset.mp u)
  obtain ⟨b,hb,right⟩ := DoubleCover.lifted_name (List.mem_toFinset.mp v)
  have same : a = b := by
    rcases left with l | l <;> rcases right with r | r <;>
      have eq := l.symm.trans r <;> simp only [leftCopy,rightCopy] at eq <;> omega
  exact Finset.disjoint_left.mp disjoint (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr (same.symm ▸ hb))

theorem crown_double_cost {g : Edges} {side : List Nat} {p : PeelPacket} {n : Nat}
    (accepted : Crown.accept g side = some p) (tail : Exact (lifted p.1) n) :
    Exact (lifted g) (2*p.2+n) ∧ ∃ t, DoubleCover.Optimal g t ∧
      (Crown.head (Crown.incident g side) side).toFinset ⊆ DoubleCover.both g t := by
  obtain ⟨_,_,independent,matched,rfl⟩ := accepted_profile accepted
  let c := Crown.incident g side
  let head := Crown.head c side
  let h := head.toFinset
  let rest := Pivot.drop g head
  have cSub : c ⊆ g := fun _ used => (Crown.incident_iff.mp used).1
  have rSub : rest ⊆ g := fun _ used => (Pivot.drop_iff.mp used).1
  have apart : Disjoint (vertices (lifted c)).toFinset (vertices (lifted rest)).toFinset :=
    lifted_disjoint (Crown.separate_regions independent)
  have headExact : Exact (lifted c) (2*head.length) :=
    bipartite_double_cost (Crown.incident_bipartite independent) (pair_minimum_exact matched)
  have joined := Components.exact_append apart headExact tail
  have lower (t : Finset Nat) (hit : edgeCover (lifted g) t) : 2*head.length+n ≤ t.card := by
    apply joined.2
    intro e found
    exact hit _ ((List.mem_append.mp found).elim (fun h => lifted_subset cSub h) (fun h => lifted_subset rSub h))
  obtain ⟨t,tIn,tHit,tSize⟩ := tail.1
  have headIn : h ⊆ (vertices c).toFinset := fun _ used =>
    List.mem_toFinset.mpr (Crown.head_iff.mp (List.mem_toFinset.mp used)).1
  have pay := DoubleCover.Tie.tight_copies headIn headIn
  let complete := packed h h ∪ t
  have legal : complete ⊆ (vertices (lifted g)).toFinset := Finset.union_subset
    (fun _ used => List.mem_toFinset.mpr (Pivot.vertices_mono (lifted_subset cSub) (List.mem_toFinset.mp (pay used))))
    (fun _ used => List.mem_toFinset.mpr (Pivot.vertices_mono (lifted_subset rSub) (List.mem_toFinset.mp (tIn used))))
  have hit : edgeCover (lifted g) complete := by
    intro f found
    obtain ⟨e,he,slots⟩ := List.mem_flatMap.mp found
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at slots
    by_cases a : e.1 ∈ h
    · rcases slots with rfl | rfl
      · exact .inl (Finset.mem_union_left _ (DoubleCover.left_mem.mpr a))
      · exact .inr (Finset.mem_union_left _ (DoubleCover.right_mem.mpr a))
    by_cases b : e.2 ∈ h
    · rcases slots with rfl | rfl
      · exact .inr (Finset.mem_union_left _ (DoubleCover.right_mem.mpr b))
      · exact .inl (Finset.mem_union_left _ (DoubleCover.left_mem.mpr b))
    have kept : e ∈ rest := Pivot.drop_iff.mpr
      ⟨he,fun selected => a (List.mem_toFinset.mpr selected),fun selected => b (List.mem_toFinset.mpr selected)⟩
    have liftedHere : f ∈ lifted rest := List.mem_flatMap.mpr ⟨e,kept,by simpa using slots⟩
    exact (tHit f liftedHere).imp (Finset.mem_union_right _) (Finset.mem_union_right _)
  have sep : Disjoint (packed h h) t := apart.mono pay tIn
  have countH : h.card = head.length := List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _)
  have cost : complete.card = 2*head.length+n := by
    rw [Finset.card_union_of_disjoint sep,DoubleCover.packed_card,tSize,countH]
    omega
  refine ⟨⟨⟨complete,legal,hit,cost⟩,lower⟩,
    ⟨complete,⟨legal,hit,fun u hu => cost.symm ▸ lower u hu⟩,?_⟩⟩
  intro v hv
  have active := Pivot.vertices_mono cSub (List.mem_toFinset.mp (headIn hv))
  apply DoubleCover.Tie.both_mem.mpr
  refine ⟨active,fun x used => ?_⟩
  have pair : x = leftCopy v ∨ x = rightCopy v := by
    simpa [DoubleCover.Tie.copies] using List.mem_toFinset.mp used
  rcases pair with rfl | rfl
  · exact Finset.mem_union_left _ (DoubleCover.left_mem.mpr hv)
  · exact Finset.mem_union_left _ (DoubleCover.right_mem.mpr hv)

private theorem exact_unique {g : Edges} {a b : Nat} (first : Exact g a) (second : Exact g b) : a = b := by
  obtain ⟨s,_,hitS,costS⟩ := first.1
  obtain ⟨t,_,hitT,costT⟩ := second.1
  exact Nat.le_antisymm (costT ▸ first.2 _ hitT) (costS ▸ second.2 _ hitS)

theorem crown_preserves_scaled_gap {g : Edges} {side : List Nat} {p : PeelPacket} {i₁ i₂ b₁ b₂ : Nat}
    (accepted : Crown.accept g side = some p) (intBefore : Exact g i₁) (intAfter : Exact p.1 i₂)
    (doubleBefore : Exact (lifted g) b₁) (doubleAfter : Exact (lifted p.1) b₂) :
    2*i₁-b₁ = 2*i₂-b₂ := by
  have first := exact_unique intBefore ((Crown.accept_rule accepted).exactLift intAfter)
  have second := exact_unique doubleBefore (crown_double_cost accepted doubleAfter).1
  omega

theorem discovered_preserves_scaled_gap {g : Edges} {p : PeelPacket} {i₁ i₂ b₁ b₂ : Nat}
    (accepted : discover g = some p) (intBefore : Exact g i₁) (intAfter : Exact p.1 i₂)
    (doubleBefore : Exact (lifted g) b₁) (doubleAfter : Exact (lifted p.1) b₂) :
    2*i₁-b₁ = 2*i₂-b₂ := by
  obtain ⟨_,a,_,_,first,_⟩ := List.findSome?_eq_some_iff.mp accepted
  obtain ⟨_,b,_,_,pair,_⟩ := List.findSome?_eq_some_iff.mp first
  exact crown_preserves_scaled_gap (g := g) (side := candidate g a b) pair
    intBefore intAfter doubleBefore doubleAfter

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition
