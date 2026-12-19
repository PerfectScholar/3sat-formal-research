import ResidualProbeSharedSeedPairCoverFrontierCoverage

/-! A table of individual choices can be exponential even when the cost is additive. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverAdditive

open Cslib.Logic.PL Cslib.Complexity
open DoubleCover.Tie.FixedPoint (Adjoins)
open TwinQuotient (WeightedQuery readWeight)
open CoverPlateau (score LocalCover)
open CoverFrontier (Choices Compatible Saves Certified)

theorem intersection_choice {P T : Finset Nat} {rows : Choices}
    (exact : ∀ (outside : Finset Nat) (d : Nat), Saves rows outside d ↔ d ≤ (outside ∩ P).card)
    (legal : T ⊆ P) (nonempty : T.Nonempty) :
    ∃ r ∈ rows, r.1.toFinset = T ∧ r.2 = T.card := by
  have room : T.card ≤ (T ∩ P).card := by rw [Finset.inter_eq_left.mpr legal]
  obtain ⟨r,hr,small,gain⟩ := ((exact _ _).mpr room).resolve_left (Finset.card_pos.mpr nonempty).ne'
  have owns : Saves rows r.1.toFinset r.2 := .inr ⟨r,hr,Finset.Subset.rfl,le_rfl⟩
  have upper := (exact _ _).mp owns
  have counted : (r.1.toFinset ∩ P).card ≤ r.1.toFinset.card :=
    Finset.card_le_card Finset.inter_subset_left
  have fits : r.1.toFinset.card ≤ T.card := Finset.card_le_card small
  exact ⟨r,hr,Finset.eq_of_subset_of_card_le small (gain.trans (upper.trans counted)),by omega⟩

theorem additive_table_lower {P : Finset Nat} {rows : Choices}
    (exact : ∀ (outside : Finset Nat) (d : Nat), Saves rows outside d ↔ d ≤ (outside ∩ P).card) :
    2^P.card - 1 ≤ rows.length := by
  let sets := P.powerset.erase ∅
  have injects : sets ⊆ rows.toFinset.image (fun r : CoverFrontier.Choice => r.1.toFinset) := by
    intro T hT
    obtain ⟨nonempty,sub⟩ := Finset.mem_erase.mp hT
    obtain ⟨r,hr,eq,_⟩ := intersection_choice exact (Finset.mem_powerset.mp sub)
      (Finset.nonempty_iff_ne_empty.mpr nonempty)
    exact Finset.mem_image.mpr ⟨r,List.mem_toFinset.mpr hr,eq⟩
  have size : sets.card = 2^P.card - 1 := by
    dsimp [sets]
    rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),Finset.card_powerset]
  rw [← size]
  exact (Finset.card_le_card injects).trans (Finset.card_image_le.trans (List.toFinset_card_le _))

def matchingEdges (n : Nat) : Edges := (List.range n).map fun i => (n+i,i)

def matchingInside (n : Nat) : List Nat := (List.range n).map (n+·)

def matchingWeights (n : Nat) : Edges := (List.range n).map fun i => (n+i,1)

def matchingQuery (n : Nat) : WeightedQuery := ((matchingEdges n,matchingWeights n),0)

theorem mem_matchingInside {n x : Nat} :
    x ∈ matchingInside n ↔ ∃ i < n, n+i = x := by simp [matchingInside]

private theorem mem_matchingEdges {n : Nat} {e : Nat × Nat} :
    e ∈ matchingEdges n ↔ ∃ i < n, (n+i,i) = e := by simp [matchingEdges]

private theorem inside_ge {n x : Nat} (h : x ∈ matchingInside n) : n ≤ x := by
  obtain ⟨i,_,rfl⟩ := mem_matchingInside.mp h
  omega

theorem matching_inner (n : Nat) : CoverPlateau.inner (matchingEdges n) (matchingInside n) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e h
  obtain ⟨edge,_,second⟩ := CoverPlateau.mem_inner.mp h
  obtain ⟨i,hi,rfl⟩ := mem_matchingEdges.mp edge
  exact (Nat.not_le_of_gt hi) (inside_ge second)

theorem matching_ports {n z : Nat} : z ∈ CoverPlateau.ports (matchingEdges n) (matchingInside n) ↔ z < n := by
  rw [CoverPlateau.mem_ports]
  constructor
  · rintro ⟨away,x,_,forward | back⟩
    · obtain ⟨i,hi,eq⟩ := mem_matchingEdges.mp forward
      have name : n+i = z := congrArg Prod.fst eq
      exact (away (mem_matchingInside.mpr ⟨i,hi,name⟩)).elim
    · obtain ⟨i,hi,eq⟩ := mem_matchingEdges.mp back
      have name : i = z := congrArg Prod.snd eq
      exact name ▸ hi
  · intro h
    exact ⟨fun inBlock => (Nat.not_le_of_gt h) (inside_ge inBlock),
      n+z,mem_matchingInside.mpr ⟨z,h,rfl⟩,.inr (mem_matchingEdges.mpr ⟨z,h,rfl⟩)⟩

theorem matching_demand (n : Nat) (outside : Finset Nat) :
    CoverPlateau.demand (matchingEdges n) (matchingInside n) outside =
      ((Finset.range n) \ outside).image (n+·) := by
  ext x
  simp only [CoverPlateau.mem_demand,matching_ports,Finset.mem_image,Finset.mem_sdiff,Finset.mem_range]
  constructor
  · rintro ⟨inside,z,hz,away,forward | back⟩
    · obtain ⟨i,hi,eq⟩ := mem_matchingEdges.mp forward
      have name : n+i = z := congrArg Prod.fst eq
      omega
    · obtain ⟨i,hi,eq⟩ := mem_matchingEdges.mp back
      have same : i = z := congrArg Prod.snd eq
      have name : n+i = x := congrArg Prod.fst eq
      exact ⟨i,⟨hi,same ▸ away⟩,name⟩
  · rintro ⟨z,⟨hz,away⟩,rfl⟩
    exact ⟨mem_matchingInside.mpr ⟨z,hz,rfl⟩,z,hz,away,.inr (mem_matchingEdges.mpr ⟨z,hz,rfl⟩)⟩

private theorem matching_weight {n x : Nat} (hx : x ∈ matchingInside n) :
    readWeight (matchingWeights n) x = 1 := by
  unfold readWeight
  cases found : (matchingWeights n).find? (fun p => p.1 == x) with
  | none =>
    obtain ⟨i,hi,eq⟩ := mem_matchingInside.mp hx
    have existsRow : (x,1) ∈ matchingWeights n :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr hi,Prod.ext eq rfl⟩
    exact (List.find?_eq_none.mp found (x,1) existsRow (by simp)).elim
  | some row =>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    rfl

theorem matching_score {n : Nat} {s : Finset Nat} (inside : s ⊆ (matchingInside n).toFinset) :
    score (matchingWeights n) s = s.card := by
  calc
    score (matchingWeights n) s = ∑ _ ∈ s, (1 : Nat) :=
      Finset.sum_congr rfl fun _ h => matching_weight (List.mem_toFinset.mp (inside h))
    _ = s.card := by simp

theorem matching_savings (n : Nat) (outside : Finset Nat) (d : Nat) :
    (∃ s, LocalCover (matchingEdges n) (matchingInside n)
      (CoverPlateau.demand (matchingEdges n) (matchingInside n) outside) s ∧
      score (matchingWeights n) s + d ≤ n) ↔ d ≤ (outside ∩ Finset.range n).card := by
  let required := CoverPlateau.demand (matchingEdges n) (matchingInside n) outside
  have legal : required ⊆ (matchingInside n).toFinset :=
    fun _ h => List.mem_toFinset.mpr (CoverPlateau.mem_demand.mp h).1
  have count : required.card = ((Finset.range n) \ outside).card := by
    dsimp [required]
    rw [matching_demand,Finset.card_image_of_injective _
      (show Function.Injective (fun x : Nat => n+x) by intro a b eq; exact Nat.add_left_cancel eq)]
  have total := Finset.card_sdiff_add_card_inter (Finset.range n) outside
  rw [Finset.card_range,Finset.inter_comm] at total
  constructor
  · rintro ⟨s,⟨inside,covered,_⟩,limit⟩
    rw [matching_score inside] at limit
    have sub : required.card ≤ s.card := Finset.card_le_card covered
    omega
  · intro possible
    have hit : edgeCover (CoverPlateau.inner (matchingEdges n) (matchingInside n)) required := by
      rw [matching_inner]
      simp [edgeCover]
    refine ⟨required,⟨legal,Finset.Subset.rfl,hit⟩,?_⟩
    rw [matching_score legal]
    omega

theorem matching_table_lower {n : Nat} {rows : Choices}
    (exact : Certified (matchingQuery n) (matchingInside n) n rows) : 2^n - 1 ≤ rows.length := by
  have law (o : Finset Nat) (d : Nat) : Saves rows o d ↔ d ≤ (o ∩ Finset.range n).card :=
    (exact o d).trans (matching_savings n o d)
  simpa only [Finset.card_range] using additive_table_lower law

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverAdditive
