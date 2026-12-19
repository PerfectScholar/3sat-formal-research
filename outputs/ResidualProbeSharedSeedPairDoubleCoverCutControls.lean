import ResidualProbeSharedSeedPairDoubleCoverCutNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.CutPrices

private def leftTriangle : Edges := [(2,3),(3,4),(4,2)]
private def rightTriangle : Edges := [(5,6),(6,7),(7,5)]
private def interiors : Edges := leftTriangle++rightTriangle

private def shared : Edges :=
  [(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6)]++interiors

private def separated : Edges :=
  [(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,5),(1,6),(1,7)]++interiors

theorem shared_cut_geometry :
    Pivot.drop shared [0,1] = interiors ∧ Pivot.drop separated [0,1] = interiors ∧
      Articulation.findCut shared = none ∧ Articulation.findCut separated = none ∧
      findTwoCut shared = some (0,1) ∧ findTwoCut separated = some (0,1) := by
  decide +kernel

theorem equal_packet_reused :
    (phasePackets shared interiors 0 1 1).length = 2 ∧
      (phasePackets separated interiors 0 1 1).length = 3 ∧
      extraCount (phasePackets shared interiors 0 1 1) = 1 ∧
      extraCount (phasePackets separated interiors 0 1 1) = 1 := by
  decide +kernel

private theorem left_exact : Pivot.Exact leftTriangle 2 := by
  refine ⟨⟨{2,3},by decide +kernel,?_,by decide +kernel⟩,?_⟩
  · unfold edgeCover leftTriangle
    decide +kernel
  · intro s covers
    have fixed := (checked_one_iff_fixed leftTriangle).mp (by decide +kernel)
    have bound := Tie.stalled_strict_bound fixed (by decide +kernel) covers
    have size : (vertices leftTriangle).toFinset.card = 3 := by decide +kernel
    omega

private theorem right_exact : Pivot.Exact rightTriangle 2 := by
  refine ⟨⟨{5,6},by decide +kernel,?_,by decide +kernel⟩,?_⟩
  · unfold edgeCover rightTriangle
    decide +kernel
  · intro s covers
    have fixed := (checked_one_iff_fixed rightTriangle).mp (by decide +kernel)
    have bound := Tie.stalled_strict_bound fixed (by decide +kernel) covers
    have size : (vertices rightTriangle).toFinset.card = 3 := by decide +kernel
    omega

theorem interiors_base : Articulation.baseCost interiors = 4 := by
  have apart : Disjoint (vertices leftTriangle).toFinset (vertices rightTriangle).toFinset := by decide +kernel
  have exactFour : Pivot.Exact interiors 4 := Components.exact_append apart left_exact right_exact
  obtain ⟨a,_,hitA,cardA⟩ := exactFour.1
  obtain ⟨b,_,hitB,cardB⟩ := (Articulation.optimum_base interiors).1
  have ab := exactFour.2 b hitB
  have ba := (Articulation.optimum_base interiors).2 a hitA
  omega

private theorem separated_cost (s : Finset Nat) (hit : edgeCover separated s) : 6 ≤ s.card := by
  let l : Finset Nat := {2,3,4}
  let r : Finset Nat := {5,6,7}
  let roots : Finset Nat := {0,1}
  let a := s ∩ l
  let b := s ∩ r
  let p := s ∩ roots
  have leftCover : edgeCover leftTriangle a := by
    intro e he
    have found : e ∈ separated := List.mem_append_right _ (List.mem_append_left _ he)
    have names : ∀ e ∈ leftTriangle, e.1 ∈ l ∧ e.2 ∈ l := by decide +kernel
    exact (hit e found).imp (fun h => Finset.mem_inter.mpr ⟨h,(names e he).1⟩)
      (fun h => Finset.mem_inter.mpr ⟨h,(names e he).2⟩)
  have rightCover : edgeCover rightTriangle b := by
    intro e he
    have found : e ∈ separated := List.mem_append_right _ (List.mem_append_right _ he)
    have names : ∀ e ∈ rightTriangle, e.1 ∈ r ∧ e.2 ∈ r := by decide +kernel
    exact (hit e found).imp (fun h => Finset.mem_inter.mpr ⟨h,(names e he).1⟩)
      (fun h => Finset.mem_inter.mpr ⟨h,(names e he).2⟩)
  have lowA := left_exact.2 a leftCover
  have lowB := right_exact.2 b rightCover
  have leftIncident : ∀ x ∈ l, (0,x) ∈ separated := by decide +kernel
  have rightIncident : ∀ x ∈ r, (1,x) ∈ separated := by decide +kernel
  have leftMarked (missing : 0 ∉ s) : 3 ≤ a.card := by
    have sub : l ⊆ a := fun x hx => Finset.mem_inter.mpr ⟨(hit _ (leftIncident x hx)).resolve_left missing,hx⟩
    exact (by decide +kernel : 3 ≤ l.card).trans (Finset.card_le_card sub)
  have rightMarked (missing : 1 ∉ s) : 3 ≤ b.card := by
    have sub : r ⊆ b := fun x hx => Finset.mem_inter.mpr ⟨(hit _ (rightIncident x hx)).resolve_left missing,hx⟩
    exact (by decide +kernel : 3 ≤ r.card).trans (Finset.card_le_card sub)
  have namesApart : Disjoint l r := by decide +kernel
  have rootsApart : Disjoint (l∪r) roots := by decide +kernel
  have aApartB : Disjoint a b := namesApart.mono Finset.inter_subset_right Finset.inter_subset_right
  have abApartP : Disjoint (a∪b) p := rootsApart.mono
    (Finset.union_subset_union Finset.inter_subset_right Finset.inter_subset_right) Finset.inter_subset_right
  have sub : (a∪b)∪p ⊆ s :=
    Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left
  have cap := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint abApartP,Finset.card_union_of_disjoint aApartB] at cap
  by_cases zero : 0 ∈ s <;> by_cases one : 1 ∈ s
  · have all : roots ⊆ p := by intro x hx; simp [roots] at hx; rcases hx with rfl | rfl <;> simp [p,roots,zero,one]
    have floors := (by decide +kernel : 2 ≤ roots.card).trans (Finset.card_le_card all)
    omega
  · have member : 0 ∈ p := Finset.mem_inter.mpr ⟨zero,by decide +kernel⟩
    have floors := Finset.card_pos.mpr ⟨0,member⟩
    have raise := rightMarked one
    omega
  · have member : 1 ∈ p := Finset.mem_inter.mpr ⟨one,by decide +kernel⟩
    have floors := Finset.card_pos.mpr ⟨1,member⟩
    have raise := leftMarked zero
    omega
  · have raiseA := leftMarked zero
    have raiseB := rightMarked one
    omega

theorem opposite_five_answers :
    solveTwoCut (shared,5) = true ∧ solveTwoCut (separated,5) = false := by
  constructor
  · apply (solve_two_cut_exact _).mpr
    refine ⟨{2,3,4,5,6},?_,by decide +kernel⟩
    unfold edgeCover shared interiors leftTriangle rightTriangle
    decide +kernel
  · apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨s,cover,bound⟩ := (solve_two_cut_exact _).mp yes
    have lower := separated_cost s cover
    change s.card ≤ 5 at bound
    omega

theorem separated_six_answer : solveTwoCut (separated,6) = true := by
  apply (solve_two_cut_exact _).mpr
  apply cut_full_payment separated [0,1] 6
  rw [shared_cut_geometry.2.1,interiors_base]
  decide

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.CutPrices
