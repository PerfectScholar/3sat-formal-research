import ResidualProbeSharedSeedPairDoubleCoverArticulationPrices

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.Articulation

open Pivot (Exact drop drop_iff neighbors)

def ScopedTie (h : Edges) (pins : List Nat) (price : Nat) : Prop :=
  ∃ s : Finset Nat, s ⊆ (vertices h).toFinset ∧ edgeCover h s ∧
    (localPins h pins).toFinset ⊆ s ∧ s.card ≤ price

private theorem name_set_append (a b : Edges) :
    (vertices (a++b)).toFinset = (vertices a).toFinset ∪ (vertices b).toFinset := by
  ext x
  simp only [Finset.mem_union,List.mem_toFinset,vertices_iff,List.mem_append]
  aesop

private theorem restrict_cover {g : Edges} {s : Finset Nat} (cover : edgeCover g s) :
    edgeCover g (s ∩ (vertices g).toFinset) := by
  intro e used
  have first := List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,used,Or.inl rfl⟩)
  have second := List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,used,Or.inr rfl⟩)
  exact (cover e used).imp (fun h => Finset.mem_inter.mpr ⟨h,first⟩)
    (fun h => Finset.mem_inter.mpr ⟨h,second⟩)

private theorem name_set_disjoint_flatten {h : Edges} {tail : List Edges}
    (separate : ∀ b ∈ tail, Disjoint (vertices h).toFinset (vertices b).toFinset) :
    Disjoint (vertices h).toFinset (vertices tail.flatten).toFinset := by
  apply Finset.disjoint_left.mpr
  intro v first last
  obtain ⟨e,he,side⟩ := vertices_iff.mp (List.mem_toFinset.mp last)
  obtain ⟨b,hb,use⟩ := List.mem_flatten.mp he
  exact Finset.disjoint_left.mp (separate b hb) first
    (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,use,side⟩))

private theorem pin_mem {h : Edges} {pins : List Nat} {x : Nat} :
    x ∈ (localPins h pins).toFinset ↔ x ∈ pins ∧ x ∈ (vertices h).toFinset := by
  simp only [List.mem_toFinset,local_pins_exact]

private theorem combine_ties {a b : Edges} {pins : List Nat} {p q : Nat}
    (first : ScopedTie a pins p) (last : ScopedTie b pins q) :
    ScopedTie (a++b) pins (p+q) := by
  obtain ⟨s,inA,hitA,paidA,costA⟩ := first
  obtain ⟨t,inB,hitB,paidB,costB⟩ := last
  refine ⟨s∪t,?_,?_,?_,(Finset.card_union_le _ _).trans (Nat.add_le_add costA costB)⟩
  · rw [name_set_append]
    exact Finset.union_subset_union inA inB
  · intro e used
    rcases List.mem_append.mp used with left | right
    · exact (hitA e left).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
    · exact (hitB e right).imp (Finset.mem_union_right _) (Finset.mem_union_right _)
  · intro x hx
    obtain ⟨pin,live⟩ := pin_mem.mp hx
    rw [name_set_append,Finset.mem_union] at live
    exact live.elim
      (fun a => Finset.mem_union_left _ (paidA (pin_mem.mpr ⟨pin,a⟩)))
      (fun b => Finset.mem_union_right _ (paidB (pin_mem.mpr ⟨pin,b⟩)))

private theorem split_tie {a b : Edges} {pins : List Nat} {p q : Nat}
    (apart : Disjoint (vertices a).toFinset (vertices b).toFinset)
    (optA : Exact a p) (optB : Exact b q) (found : ScopedTie (a++b) pins (p+q)) :
    ScopedTie a pins p ∧ ScopedTie b pins q := by
  obtain ⟨s,_,hit,paid,cost⟩ := found
  let x := s ∩ (vertices a).toFinset
  let y := s ∩ (vertices b).toFinset
  have hitA : edgeCover a x := restrict_cover (fun e he => hit e (List.mem_append_left _ he))
  have hitB : edgeCover b y := restrict_cover (fun e he => hit e (List.mem_append_right _ he))
  have marked {z : Nat} (inPins : z ∈ pins) (inNames : z ∈ (vertices (a++b)).toFinset) : z ∈ s :=
    paid (pin_mem.mpr ⟨inPins,inNames⟩)
  have pinA : (localPins a pins).toFinset ⊆ x := by
    intro z hz
    obtain ⟨inPins,inA⟩ := pin_mem.mp hz
    have live : z ∈ (vertices (a++b)).toFinset := by rw [name_set_append]; exact Finset.mem_union_left _ inA
    exact Finset.mem_inter.mpr ⟨marked inPins live,inA⟩
  have pinB : (localPins b pins).toFinset ⊆ y := by
    intro z hz
    obtain ⟨inPins,inB⟩ := pin_mem.mp hz
    have live : z ∈ (vertices (a++b)).toFinset := by rw [name_set_append]; exact Finset.mem_union_right _ inB
    exact Finset.mem_inter.mpr ⟨marked inPins live,inB⟩
  have apartXY : Disjoint x y := apart.mono Finset.inter_subset_right Finset.inter_subset_right
  have inside : x∪y ⊆ s := Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have sum := (Finset.card_le_card inside).trans cost
  rw [Finset.card_union_of_disjoint apartXY] at sum
  have lowerA := optA.2 x hitA
  have lowerB := optB.2 y hitB
  exact ⟨⟨x,Finset.inter_subset_right,hitA,pinA,by omega⟩,⟨y,Finset.inter_subset_right,hitB,pinB,by omega⟩⟩

theorem ties_at_exact_sum (parts : List Edges) (pins : List Nat)
    (apart : parts.Pairwise fun a b => Disjoint (vertices a).toFinset (vertices b).toFinset) :
    (∀ h ∈ parts, ScopedTie h pins (minimumCost h)) ↔
      ScopedTie parts.flatten pins (parts.map minimumCost).sum := by
  induction parts with
  | nil => simp [ScopedTie,localPins,vertices,edgeCover]
  | cons h tail ih =>
    obtain ⟨separate,disjoint⟩ := List.pairwise_cons.mp apart
    have tailOpt := exact_sum_parts tail minimumCost disjoint (fun g _ => minimum_cost_exact g)
    simp only [List.forall_mem_cons,List.flatten_cons,List.map_cons,List.sum_cons]
    rw [ih disjoint]
    exact ⟨fun ⟨left,right⟩ => combine_ties left right,
      split_tie (name_set_disjoint_flatten separate) (minimum_cost_exact h) tailOpt⟩

def baseCost (h : Edges) : Nat := ((Components.split h).map minimumCost).sum

theorem optimum_base (h : Edges) : Exact h (baseCost h) :=
  split_minimum_exact h

theorem all_ties_at_base (h : Edges) (pins : List Nat) :
    (∀ part ∈ Components.split h, ScopedTie part pins (minimumCost part)) ↔ ScopedTie h pins (baseCost h) := by
  rw [ties_at_exact_sum _ pins (Components.split_disjoint h)]
  have names : (vertices (Components.split h).flatten).toFinset = (vertices h).toFinset := by
    ext x
    simp only [List.mem_toFinset,vertices_iff,Components.split_edges]
  have same (s : Finset Nat) : edgeCover (Components.split h).flatten s ↔ edgeCover h s := by
    simp only [edgeCover,Components.split_edges]
  have filter : (localPins (Components.split h).flatten pins).toFinset = (localPins h pins).toFinset := by
    ext x
    simp only [pin_mem,names]
  simp only [ScopedTie,names,same,filter,baseCost]

theorem force_at_base (h : Edges) (pins : List Nat) :
    (∃ s : Finset Nat, edgeCover h s ∧ pins.toFinset ⊆ s ∧ s.card ≤ baseCost h) ↔
      pins ⊆ vertices h ∧ (∀ part ∈ Components.split h, ScopedTie part pins (minimumCost part)) := by
  rw [all_ties_at_base]
  constructor
  · rintro ⟨s,hit,required,cap⟩
    let t := s ∩ (vertices h).toFinset
    have tHit : edgeCover h t := restrict_cover hit
    have sub : t ⊆ s := Finset.inter_subset_left
    have tight := (optimum_base h).2 t tHit
    have eq : t = s := Finset.eq_of_subset_of_card_le sub (by omega)
    have active : s ⊆ (vertices h).toFinset := eq ▸ Finset.inter_subset_right
    refine ⟨fun x hx => List.mem_toFinset.mp (active (required (List.mem_toFinset.mpr hx))),s,active,hit,?_,cap⟩
    exact fun x hx => required (List.mem_toFinset.mpr (pin_mem.mp hx).1)
  · rintro ⟨active,s,_,hit,required,cap⟩
    exact ⟨s,hit,fun x hx => required (pin_mem.mpr
      ⟨List.mem_toFinset.mp hx,List.mem_toFinset.mpr (active (List.mem_toFinset.mp hx))⟩),cap⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.Articulation
