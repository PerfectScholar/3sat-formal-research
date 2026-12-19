import ResidualProbeSharedSeedPairCoverTwoPortGadget

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices

open TwinQuotient (WeightedQuery weightedWithin)
open CoverPlateau (ports inner score)
open Gadget (Slots labels)

def contract (q : WeightedQuery) (xs : List Nat) (u v : Nat) (s : Slots) (t : Prices) : WeightedQuery :=
  let p := code t
  ((Pivot.drop q.1.1 xs ++ Gadget.edges u v s p,Gadget.store q.1.2 s p),q.2-p.fixed)

private theorem split_score (w : Edges) (a b : Finset Nat) :
    score w a = score w (a \ b) + score w (a ∩ b) := by
  have apart := Finset.disjoint_sdiff_inter a b
  have same := Finset.sdiff_union_inter a b
  unfold score
  rw [← Finset.sum_union apart,same]

private theorem outside_cost {s : Slots} {o t : Finset Nat}
    (outside : Disjoint o (labels s).toFinset) (inside : t ⊆ (labels s).toFinset)
    (w : Edges) (p : Pieces) : score (Gadget.store w s p) (o ∪ t) =
      score w o + score (Gadget.store w s p) t := by
  have same : score (Gadget.store w s p) o = score w o := by
    apply Finset.sum_congr rfl
    intro x hx
    exact Gadget.read_outside (fun h => Finset.disjoint_left.mp outside hx (List.mem_toFinset.mpr h)) w p
  have apart : Disjoint o t := outside.mono_right inside
  exact (Finset.sum_union apart).trans (congrArg (· + score (Gadget.store w s p) t) same)

private theorem appended {g h : Edges} {s : Finset Nat} :
    edgeCover (g++h) s ↔ edgeCover g s ∧ edgeCover h s := by
  constructor
  · exact fun hit => ⟨fun _ he => hit _ (List.mem_append_left _ he),fun _ he => hit _ (List.mem_append_right _ he)⟩
  · exact fun ⟨first,second⟩ e hit => (List.mem_append.mp hit).elim (first e) (second e)

private theorem endpoints {e : Nat × Nat} {u v : Nat} {s : Slots} {p : Pieces} (h : e ∈ Gadget.edges u v s p) :
    (e.1 = u ∨ e.1 = v ∨ e.1 ∈ labels s) ∧ (e.2 = u ∨ e.2 = v ∨ e.2 ∈ labels s) := by
  cases style : p.series <;> simp [Gadget.edges,style] at h
  · rcases h with rfl | rfl | rfl | rfl <;> simp [labels]
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [labels]

theorem contract_exact {q : WeightedQuery} {xs : List Nat} {u v : Nat} {s : Slots} {t : Prices}
    (boundary : ports q.1.1 xs = [u,v])
    (valid : (labels s).Nodup) (slotsInside : labels s ⊆ xs)
    (profile : Profile q.1.1 q.1.2 xs u v t) :
    weightedWithin q ↔ (code t).fixed ≤ q.2 ∧ weightedWithin (contract q xs u v s t) := by
  let p := code t
  have uPort : u ∈ ports q.1.1 xs := by simp [boundary]
  have vPort : v ∈ ports q.1.1 xs := by simp [boundary]
  have uOutside := (CoverPlateau.mem_ports.mp uPort).1
  have vOutside := (CoverPlateau.mem_ports.mp vPort).1
  have uOff : u ∉ labels s := fun h => uOutside (slotsInside h)
  have vOff : v ∉ labels s := fun h => vOutside (slotsInside h)
  have good := profile_inequalities profile
  have chooseProfile (o : Finset Nat) :
      CoverPlateau.LocalMin q.1.1 q.1.2 xs (CoverPlateau.demand q.1.1 xs o)
        (atMask t (decide (u ∉ o)) (decide (v ∉ o))) := by
    rw [demanded boundary]
    exact profile _ _
  have price (o : Finset Nat) :
      atMask t (decide (u ∉ o)) (decide (v ∉ o)) =
        p.fixed + variablePrice p (decide (u ∉ o)) (decide (v ∉ o)) := code_exact good _ _
  have separate (all : Finset Nat) : Disjoint (all \ xs.toFinset) (labels s).toFinset :=
    Finset.disjoint_left.mpr (fun x hx hs => (Finset.mem_sdiff.mp hx).2
      (List.mem_toFinset.mpr (slotsInside (List.mem_toFinset.mp hs))))
  constructor
  · rintro ⟨all,covers,total⟩
    let o := all \ xs.toFinset
    have ⟨outside,inside⟩ := CoverPlateau.original_split (xs := xs) covers
    have lower := (chooseProfile o).lower _ inside
    have sum := split_score q.1.2 all xs.toFinset
    have away : Disjoint o (labels s).toFinset := separate all
    obtain ⟨pick,sub,hit,eq⟩ := Gadget.gadget_witness valid away uOff vOff q.1.2 (p := p)
    have newPrice := outside_cost away sub q.1.2 p
    have oldPrice := price o
    change score q.1.2 all ≤ q.2 at total
    have bound : p.fixed + score (Gadget.store q.1.2 s p) (o ∪ pick) ≤ q.2 := by
      change score q.1.2 all = score q.1.2 o + _ at sum
      omega
    refine ⟨by exact (Nat.le_add_right ..).trans bound,o ∪ pick,?_,?_⟩
    · apply appended.mpr
      exact ⟨fun e he => (outside e he).imp (Finset.mem_union_left _) (Finset.mem_union_left _),hit⟩
    · change score (Gadget.store q.1.2 s p) (o ∪ pick) ≤ q.2-p.fixed
      omega
  · rintro ⟨base,all,covers,total⟩
    let o := all \ xs.toFinset
    let pick := all ∩ (labels s).toFinset
    have inSlots : pick ⊆ (labels s).toFinset := Finset.inter_subset_right
    have away : Disjoint o (labels s).toFinset := separate all
    have picked (x : Nat) (scope : x ∉ xs ∨ x ∈ labels s) (chosen : x ∈ all) : x ∈ o ∪ pick :=
      scope.elim
        (fun off => Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨chosen,fun h => off (List.mem_toFinset.mp h)⟩))
        (fun slot => Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨chosen,List.mem_toFinset.mpr slot⟩))
    have ⟨oldEdges,gadgetEdges⟩ := (appended (g := Pivot.drop q.1.1 xs) (h := Gadget.edges u v s p)).mp covers
    have outer : edgeCover (Pivot.drop q.1.1 xs) o := by
      intro e he
      obtain ⟨_,l,r⟩ := Pivot.drop_iff.mp he
      exact (oldEdges e he).imp
        (fun h => Finset.mem_sdiff.mpr ⟨h,fun x => l (List.mem_toFinset.mp x)⟩)
        (fun h => Finset.mem_sdiff.mpr ⟨h,fun x => r (List.mem_toFinset.mp x)⟩)
    have gadget : edgeCover (Gadget.edges u v s p) (o ∪ pick) := by
      intro e he
      obtain ⟨first,second⟩ := endpoints he
      have permit (x : Nat) (h : x = u ∨ x = v ∨ x ∈ labels s) : x ∉ xs ∨ x ∈ labels s := by
        rcases h with rfl | rfl | l
        · exact .inl uOutside
        · exact .inl vOutside
        · exact .inr l
      exact (gadgetEdges e he).imp (picked _ (permit _ first)) (picked _ (permit _ second))
    have sub : o ∪ pick ⊆ all := Finset.union_subset Finset.sdiff_subset Finset.inter_subset_left
    have lower := Gadget.gadget_lower valid inSlots away uOff vOff gadget q.1.2
    have costNew := outside_cost away inSlots q.1.2 p
    have mono : score (Gadget.store q.1.2 s p) (o ∪ pick) ≤ score (Gadget.store q.1.2 s p) all :=
      Finset.sum_le_sum_of_subset sub
    obtain ⟨neighbors,localHit,localCost⟩ := (chooseProfile o).exists_cover
    have dis : Disjoint o neighbors := Finset.disjoint_left.mpr (fun _ ho hi =>
      (Finset.mem_sdiff.mp ho).2 (localHit.1 hi))
    refine ⟨o ∪ neighbors,CoverPlateau.original_join outer localHit,?_⟩
    change p.fixed ≤ q.2 at base
    change score (Gadget.store q.1.2 s p) all ≤ q.2-p.fixed at total
    change score q.1.2 (o ∪ neighbors) ≤ q.2
    have actual : score q.1.2 (o ∪ neighbors) = score q.1.2 o + score q.1.2 neighbors :=
      Finset.sum_union dis
    have oldPrice := price o
    omega

theorem contract_fewer_vertices {q : WeightedQuery} {xs : List Nat} {u v : Nat} {s : Slots} (t : Prices)
    (boundary : ports q.1.1 xs = [u,v])
    (scope : xs ⊆ vertices q.1.1) (unique : xs.Nodup) (size : 4 < xs.length) :
    (vertices (contract q xs u v s t).1.1).toFinset.card < (vertices q.1.1).toFinset.card := by
  let old := (vertices q.1.1).toFinset
  let outside := old \ xs.toFinset
  have enter (z : Nat) (h : z ∈ ports q.1.1 xs) : z ∈ outside := by
    obtain ⟨off,x,_,hit⟩ := CoverPlateau.mem_ports.mp h
    have oldVertex : z ∈ vertices q.1.1 := vertices_iff.mpr
      (hit.elim (fun he => ⟨(z,x),he,.inl rfl⟩) (fun he => ⟨(x,z),he,.inr rfl⟩))
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr oldVertex,
      fun inside => off (List.mem_toFinset.mp inside)⟩
  have outer (e : Nat × Nat) (he : e ∈ Pivot.drop q.1.1 xs) :
      e.1 ∈ outside ∧ e.2 ∈ outside := by
    obtain ⟨oldEdge,off₁,off₂⟩ := Pivot.drop_iff.mp he
    exact ⟨Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,oldEdge,.inl rfl⟩),
        fun h => off₁ (List.mem_toFinset.mp h)⟩,
      Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,oldEdge,.inr rfl⟩),
        fun h => off₂ (List.mem_toFinset.mp h)⟩⟩
  have add (x : Nat) (hx : x = u ∨ x = v ∨ x ∈ labels s) :
      x ∈ outside ∪ (labels s).toFinset := by
    rcases hx with first | second | label
    · exact Finset.mem_union_left _ (enter x (by simp [boundary,first]))
    · exact Finset.mem_union_left _ (enter x (by simp [boundary,second]))
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr label)
  have sub : (vertices (contract q xs u v s t).1.1).toFinset ⊆ outside ∪ (labels s).toFinset := by
    intro x hx
    obtain ⟨e,he,side⟩ := vertices_iff.mp (List.mem_toFinset.mp hx)
    change e ∈ Pivot.drop q.1.1 xs ++ Gadget.edges u v s (code t) at he
    rcases List.mem_append.mp he with keep | new
    · exact Finset.mem_union_left _ (side.elim (· ▸ (outer e keep).1) (· ▸ (outer e keep).2))
    · exact side.elim (· ▸ add e.1 (endpoints new).1) (· ▸ add e.2 (endpoints new).2)
  have regionInside : xs.toFinset ⊆ old := fun _ h =>
    List.mem_toFinset.mpr (scope (List.mem_toFinset.mp h))
  have cardOutside : outside.card = old.card - xs.length := by
    rw [show outside = old \ xs.toFinset from rfl,Finset.card_sdiff_of_subset regionInside,
      List.toFinset_card_of_nodup unique]
  have fit : xs.length ≤ old.card :=
    (List.toFinset_card_of_nodup unique) ▸ Finset.card_le_card regionInside
  have labelsCard : (labels s).toFinset.card ≤ 4 := (List.toFinset_card_le _).trans_eq rfl
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le outside (labels s).toFinset)
  change _ < old.card
  omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices
