import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointLocalPositionsSparse

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.LocalPositions.Sparse

open ColourApexFold.SquareParityPadding (Loopless)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)

set_option maxRecDepth 18000
set_option maxHeartbeats 1560000

noncomputable section

def ProperOn (G : SimpleGraph Nat) (s : Set Nat) (p : Nat → Color) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → p u ≠ p v

theorem proper_restrict {G : SimpleGraph Nat} {s t : Set Nat} (sub : s ⊆ t) {p : Nat → Color}
    (good : ProperOn G t p) : ProperOn G s p := fun u hu v hv => good u (sub hu) v (sub hv)

theorem sparse_has_leaf {G : SimpleGraph Nat} (sparse : SparseUpTo G 20) {t : Finset Nat}
    (nonempty : t.Nonempty) (size : t.card ≤ 20) :
    ∃ x ∈ t,(nearIn G t x).card ≤ 1 := by
  classical
  let H := G.induce (↑t : Set Nat)
  by_contra! large
  have lower : ∀ v : (↑t : Set Nat), (2 : Nat) ≤ H.degree v := by
    intro v
    have enough := large v.val v.property
    rw [degree_count_induced] at enough
    exact enough
  have total : (∑ _ : (↑t : Set Nat), (2 : Nat)) ≤ ∑ v, H.degree v :=
    Finset.sum_le_sum (fun v _ => lower v)
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at total
  have bound : 2*t.card ≤ 2*(edgesOn G t).card := by
    rw [edge_count_induced]
    simpa [H,Nat.mul_comm] using total
  have edgeCount := sparse t nonempty size
  omega

private theorem one_old_neighbour {G : SimpleGraph Nat} {base : Finset Nat}
    (closed : Closed G (↑base : Set Nat)) {x : Nat} (outside : x ∉ base) :
    (nearIn G base x).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨aIn,xa⟩ := mem_nearIn.mp ha
  obtain ⟨bIn,xb⟩ := mem_nearIn.mp hb
  by_contra apart
  exact outside (closed x a b xa xb aIn bIn apart)

theorem add_vertex_three_colour {G : SimpleGraph Nat} {s : Finset Nat} {x : Nat}
    (outside : x ∉ s) (small : (nearIn G s x).card ≤ 2) {p : Nat → Color}
    (before : ProperOn G (↑s : Set Nat) p) :
    ∃ q, ProperOn G (↑(insert x s) : Set Nat) q ∧ Agrees s q p := by
  classical
  let blocked := (nearIn G s x).image p
  have enough : blocked.card < Fintype.card Color := by
    have imageCount : blocked.card ≤ 2 := (Finset.card_image_le).trans small
    change blocked.card < 3
    omega
  have hasColour : ∃ c : Color,c ∉ blocked := by
    by_contra! all
    have contained : (Finset.univ : Finset Color) ⊆ blocked := fun c _ => all c
    have impossible := Finset.card_le_card contained
    rw [Finset.card_univ] at impossible
    exact (Nat.not_le_of_gt enough) impossible
  obtain ⟨fresh,allowed⟩ := hasColour
  let q : Nat → Color := fun v => if v = x then fresh else p v
  have old (v : Nat) (inside : v ∈ s) : q v = p v := by
    have neq : v ≠ x := fun eq => outside (eq ▸ inside)
    simp [q,neq]
  have new {v : Nat} (live : v ∈ s) (edge : G.Adj x v) : q x ≠ q v := by
    rw [old v live]
    change (if x = x then fresh else p x) ≠ p v
    simp only [ite_true]
    intro bad
    exact allowed (Finset.mem_image.mpr ⟨v,mem_nearIn.mpr ⟨live,edge⟩,bad.symm⟩)
  refine ⟨q,?_,old⟩
  intro u hu v hv link
  rcases Finset.mem_insert.mp hu with rfl | uIn <;> rcases Finset.mem_insert.mp hv with rfl | vIn
  · exact (G.irrefl link).elim
  · exact new vIn link
  · exact (new uIn link.symm).symm
  · rw [old _ uIn,old _ vIn]
    exact before _ uIn _ vIn link

theorem extend_three_colour {G : SimpleGraph Nat} (sparse : SparseUpTo G 20)
    {base : Finset Nat} (closed : Closed G (↑base : Set Nat)) {p : Nat → Color}
    (before : ProperOn G (↑base : Set Nat) p) (rest : Finset Nat)
    (separate : Disjoint base rest) (size : rest.card ≤ 20) :
    ∃ q, ProperOn G (↑(base ∪ rest) : Set Nat) q ∧ Agrees base q p := by
  classical
  induction rest using Finset.strongInductionOn with
  | _ rest ih =>
    by_cases empty : rest = ∅
    · subst rest
      exact ⟨p,by simpa using before,fun _ _ => rfl⟩
    obtain ⟨x,found,leaf⟩ := sparse_has_leaf sparse (Finset.nonempty_iff_ne_empty.mpr empty) size
    let remainder := rest.erase x
    have sub : remainder ⊆ rest := Finset.erase_subset _ _
    have outside : x ∉ base := fun old => Finset.disjoint_left.mp separate old found
    have disjoint : Disjoint base remainder := separate.mono_right sub
    have smaller := Finset.card_le_card sub
    obtain ⟨q,filled,agree⟩ := ih remainder (Finset.erase_ssubset found) disjoint (smaller.trans size)
    let prev := base ∪ remainder
    have count : (nearIn G prev x).card ≤ 2 := by
      have unionBound : nearIn G prev x ⊆ nearIn G base x ∪ nearIn G rest x := by
        intro y seen
        obtain ⟨inPrev,edge⟩ := mem_nearIn.mp seen
        rcases Finset.mem_union.mp inPrev with old | other
        · exact Finset.mem_union_left _ (mem_nearIn.mpr ⟨old,edge⟩)
        · exact Finset.mem_union_right _ (mem_nearIn.mpr ⟨sub other,edge⟩)
      exact (Finset.card_le_card unionBound).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (one_old_neighbour closed outside) leaf))
    have outsidePrev : x ∉ prev := fun yes => (Finset.mem_union.mp yes).elim outside (Finset.notMem_erase x rest)
    obtain ⟨out,valid,stable⟩ := add_vertex_three_colour outsidePrev count filled
    have label : insert x prev = base ∪ rest := by
      ext z
      by_cases eq : z = x
      · subst z
        simp [found]
      · simp [prev,remainder,eq]
    exact ⟨out,label ▸ valid,fun v used => (stable v (Finset.mem_union_left _ used)).trans (agree v used)⟩

def strategyOfSparse {g : ColourGraph} (loopless : Loopless g)
    (sparse : SparseUpTo (asSimple g loopless) 20) : Strategy g where
  position s p := ProperOn (asSimple g loopless) (hull (asSimple g loopless) s) p
  restrict sub pos := proper_restrict (hull_mono sub) pos
  extend := by
    intro s t p sub width inside
    let G := asSimple g loopless
    obtain ⟨base,baseHull,baseSize⟩ := hull_finite_and_small sparse ((Finset.card_le_card sub).trans width)
    obtain ⟨target,targetHull,targetSize⟩ := hull_finite_and_small sparse width
    have incl : base ⊆ target := by
      intro x found
      have under : (↑base : Set Nat) ⊆ (↑target : Set Nat) := by
        rw [baseHull,targetHull]
        exact hull_mono sub
      exact under found
    have before : ProperOn G (↑base : Set Nat) p := by rwa [baseHull]
    have closed : Closed G (↑base : Set Nat) := by rw [baseHull]; exact hull_closed _ _
    have otherSize : (target \ base).card ≤ 20 :=
      (Finset.card_le_card Finset.sdiff_subset).trans (targetSize.trans (by decide))
    obtain ⟨q,good,preserves⟩ := extend_three_colour sparse closed before (target \ base)
      Finset.disjoint_sdiff otherSize
    have exactTarget : base ∪ (target \ base) = target := Finset.union_sdiff_of_subset incl
    rw [exactTarget,targetHull] at good
    refine ⟨q,good,fun x here => preserves x ?_⟩
    change x ∈ (↑base : Set Nat)
    rw [baseHull]
    exact in_hull here
  separates pos hu hv edge := pos _ (in_hull hu) _ (in_hull hv) edge

theorem strategyOfSparse_empty {g : ColourGraph} (loopless : Loopless g)
    (sparse : SparseUpTo (asSimple g loopless) 20) :
    ∃ p, (strategyOfSparse loopless sparse).position ∅ p := by
  refine ⟨fun _ => 0,?_⟩
  change ProperOn _ (hull _ ∅) _
  simp [hull_empty,ProperOn]

end

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.LocalPositions.Sparse
