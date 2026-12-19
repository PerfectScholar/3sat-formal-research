import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourCounting
import ResidualColourCutFactorNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (adjacent adjacent_symm induce induced_adjacent)
open ColourApexFold.CutFactor (Cut Valid left right mem_left mem_right left_sublist right_sublist)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

abbrev ProperPaint (g : ColourGraph) := ↥(colourings g)

private def site {g : ColourGraph} (v : Nat) (used : v ∈ g.1) : Vertices g := ⟨v,List.mem_toFinset.mpr used⟩

private theorem at_site {g : ColourGraph} (v : Vertices g) : site v.val (List.mem_toFinset.mp v.property) = v := rfl

private noncomputable def restrictPaint {g : ColourGraph} {xs : List Nat} (p : ProperPaint g)
    (subset : xs ⊆ g.1) : ProperPaint (induce g xs) := by
  refine ⟨fun v => p.val (site v.val (subset (List.mem_toFinset.mp v.property))),member_colours.mpr ?_⟩
  intro v u link
  exact member_colours.mp p.property _ _
    ((induced_adjacent (g := g) (List.mem_toFinset.mp v.property) (List.mem_toFinset.mp u.property)).symm.trans link)

private noncomputable def shiftPaint {g : ColourGraph} (p : ProperPaint g) (root : Vertices g)
    (target : Color) : ProperPaint g := by
  refine ⟨fun v => p.val v + (target - p.val root), member_colours.mpr ?_⟩
  intro u v link same
  exact (member_colours.mp p.property u v link) (add_right_cancel same)

private theorem shift_at_root {g : ColourGraph} (p : ProperPaint g) (root : Vertices g) (target : Color) :
    (shiftPaint p root target).val root = target := by
  change p.val root + (target - p.val root) = target
  abel

private theorem port_original {g : ColourGraph} {cut : Cut} (ok : Valid g cut) : cut.1 ∈ g.1 :=
  (ok.1.outside cut.1 rfl).1

private theorem port_left {g : ColourGraph} {cut : Cut} (ok : Valid g cut) : cut.1 ∈ left g cut :=
  mem_left.mpr ⟨port_original ok,Or.inl rfl⟩

private theorem port_right {g : ColourGraph} {cut : Cut} (ok : Valid g cut) : cut.1 ∈ right g cut :=
  mem_right.mpr (ok.1.outside cut.1 rfl)

private theorem cut_edges {g : ColourGraph} {cut : Cut} (ok : Valid g cut) {u v : Nat}
    (hu : u ∈ g.1) (hv : v ∈ g.1) (link : adjacent g u v = true) :
    (u ∈ left g cut ∧ v ∈ left g cut) ∨ (u ∈ right g cut ∧ v ∈ right g cut) := by
  by_cases a : u ∈ cut.2
  · refine Or.inl ⟨mem_left.mpr ⟨hu,Or.inr a⟩,mem_left.mpr ⟨hv,?_⟩⟩
    rcases ok.1.closed u a v hv link with e | both
    · exact Or.inl (Option.some.inj e).symm
    · exact Or.inr both
  by_cases b : v ∈ cut.2
  · refine Or.inl ⟨mem_left.mpr ⟨hu,?_⟩,mem_left.mpr ⟨hv,Or.inr b⟩⟩
    rcases ok.1.closed v b u hu ((adjacent_symm g _ _).trans link) with e | both
    · exact Or.inl (Option.some.inj e).symm
    · exact Or.inr both
  · exact Or.inr ⟨mem_right.mpr ⟨hu,a⟩,mem_right.mpr ⟨hv,b⟩⟩

private noncomputable def mergePaint {g : ColourGraph} {cut : Cut} (ok : Valid g cut)
    (inside : ProperPaint (induce g (left g cut))) (outside : ProperPaint (induce g (right g cut)))
    (matchPort : inside.val (site cut.1 (port_left ok)) = outside.val (site cut.1 (port_right ok))) :
    ProperPaint g := by
  let paint (v : Vertices g) : Color :=
    if h : v.val ∈ cut.2 then inside.val (site v.val (mem_left.mpr ⟨List.mem_toFinset.mp v.property,Or.inr h⟩))
    else outside.val (site v.val (mem_right.mpr ⟨List.mem_toFinset.mp v.property,h⟩))
  have readsLeft (v : Vertices g) (there : v.val ∈ left g cut) : paint v = inside.val (site v.val there) := by
    rcases (mem_left.mp there).2 with atPort | near
    · have same : v = site cut.1 (port_original ok) := Subtype.ext atPort
      subst v
      simpa only [paint,site,dite_eq_right (ok.1.outside cut.1 rfl).2] using matchPort.symm
    · simp only [paint,dite_eq_left near]
  have readsRight (v : Vertices g) (there : v.val ∈ right g cut) : paint v = outside.val (site v.val there) := by
    simp only [paint,dite_eq_right (mem_right.mp there).2]
  refine ⟨paint,member_colours.mpr ?_⟩
  intro u v link
  rcases cut_edges ok (List.mem_toFinset.mp u.property) (List.mem_toFinset.mp v.property) link with insideBoth | outsideBoth
  · rw [readsLeft _ insideBoth.1,readsLeft _ insideBoth.2]
    exact member_colours.mp inside.property _ _ ((induced_adjacent (g := g) insideBoth.1 insideBoth.2).trans link)
  · rw [readsRight _ outsideBoth.1,readsRight _ outsideBoth.2]
    exact member_colours.mp outside.property _ _ ((induced_adjacent (g := g) outsideBoth.1 outsideBoth.2).trans link)

private theorem merge_read_left {g : ColourGraph} {cut : Cut} (ok : Valid g cut)
    {inside : ProperPaint (induce g (left g cut))} {outside : ProperPaint (induce g (right g cut))}
    (agree : inside.val (site cut.1 (port_left ok)) = outside.val (site cut.1 (port_right ok)))
    (v : Vertices g) (hv : v.val ∈ left g cut) :
    (mergePaint ok inside outside agree).val v = inside.val (site v.val hv) := by
  rcases (mem_left.mp hv).2 with atPort | near
  · have same : v = site cut.1 (port_original ok) := Subtype.ext atPort
    subst v
    simpa only [mergePaint,site,dite_eq_right (ok.1.outside cut.1 rfl).2] using agree.symm
  · simp only [mergePaint,dite_eq_left near]

private theorem merge_read_right {g : ColourGraph} {cut : Cut} (ok : Valid g cut)
    {inside : ProperPaint (induce g (left g cut))} {outside : ProperPaint (induce g (right g cut))}
    (agree : inside.val (site cut.1 (port_left ok)) = outside.val (site cut.1 (port_right ok)))
    (v : Vertices g) (hv : v.val ∈ right g cut) :
    (mergePaint ok inside outside agree).val v = outside.val (site v.val hv) := by
  simp only [mergePaint,dite_eq_right (mem_right.mp hv).2]

private theorem restrict_left_merge {g : ColourGraph} {cut : Cut} (ok : Valid g cut)
    {a : ProperPaint (induce g (left g cut))} {b : ProperPaint (induce g (right g cut))}
    (h : a.val (site cut.1 (port_left ok)) = b.val (site cut.1 (port_right ok))) :
    restrictPaint (mergePaint ok a b h) (left_sublist g cut).subset = a := by
  apply Subtype.ext
  funext v
  have used : v.val ∈ left g cut := List.mem_toFinset.mp v.property
  exact merge_read_left ok h (site v.val ((left_sublist g cut).subset used)) used

private theorem restrict_right_merge {g : ColourGraph} {cut : Cut} (ok : Valid g cut)
    {a : ProperPaint (induce g (left g cut))} {b : ProperPaint (induce g (right g cut))}
    (h : a.val (site cut.1 (port_left ok)) = b.val (site cut.1 (port_right ok))) :
    restrictPaint (mergePaint ok a b h) (right_sublist g cut).subset = b := by
  apply Subtype.ext
  funext v
  have used : v.val ∈ right g cut := List.mem_toFinset.mp v.property
  exact merge_read_right ok h (site v.val ((right_sublist g cut).subset used)) used

private theorem merge_restrict {g : ColourGraph} {cut : Cut} (ok : Valid g cut) (p : ProperPaint g)
    (h : (restrictPaint p (left_sublist g cut).subset).val (site cut.1 (port_left ok)) =
      (restrictPaint p (right_sublist g cut).subset).val (site cut.1 (port_right ok))) :
    mergePaint ok (restrictPaint p (left_sublist g cut).subset) (restrictPaint p (right_sublist g cut).subset) h = p := by
  apply Subtype.ext
  funext v
  have present := List.mem_toFinset.mp v.property
  by_cases h₁ : v.val ∈ cut.2
  · exact merge_read_left ok h v (mem_left.mpr ⟨present,Or.inr h₁⟩)
  · exact merge_read_right ok h v (mem_right.mpr ⟨present,h₁⟩)

abbrev PinnedPaint (g : ColourGraph) (v : Vertices g) (c : Color) :=
  {p : ProperPaint g // p.val v = c}

noncomputable def articulation_pinned_equiv {g : ColourGraph} {cut : Cut} (ok : Valid g cut) (c : Color) :
    PinnedPaint g (site cut.1 (port_original ok)) c ≃
      PinnedPaint (induce g (left g cut)) (site cut.1 (port_left ok)) c ×
        PinnedPaint (induce g (right g cut)) (site cut.1 (port_right ok)) c where
  toFun p := (⟨restrictPaint p.val (left_sublist g cut).subset,p.property⟩,
    ⟨restrictPaint p.val (right_sublist g cut).subset,p.property⟩)
  invFun p := ⟨mergePaint ok p.1.val p.2.val (p.1.property.trans p.2.property.symm),
    (merge_read_right ok (p.1.property.trans p.2.property.symm) _ (port_right ok)).trans p.2.property⟩
  left_inv p := Subtype.ext (merge_restrict ok p.val rfl)
  right_inv p := Prod.ext (Subtype.ext (restrict_left_merge ok (p.1.property.trans p.2.property.symm)))
    (Subtype.ext (restrict_right_merge ok (p.1.property.trans p.2.property.symm)))

private theorem shift_back {g : ColourGraph} (p : ProperPaint g) (root : Vertices g) (target : Color) :
    shiftPaint (shiftPaint p root target) root (p.val root) = p := by
  apply Subtype.ext
  funext v
  change (p.val v + (target - p.val root)) + (p.val root - (shiftPaint p root target).val root) = p.val v
  rw [shift_at_root]
  abel

private theorem merge_left_congr {g : ColourGraph} {cut : Cut} (ok : Valid g cut)
    {a a' : ProperPaint (induce g (left g cut))} {b : ProperPaint (induce g (right g cut))}
    (same : a = a') (h : a.val (site cut.1 (port_left ok)) = b.val (site cut.1 (port_right ok)))
    (h' : a'.val (site cut.1 (port_left ok)) = b.val (site cut.1 (port_right ok))) :
    mergePaint ok a b h = mergePaint ok a' b h' := by
  subst a'
  rfl

noncomputable def articulation_colouring_equiv {g : ColourGraph} {cut : Cut} (ok : Valid g cut) :
    Color × ProperPaint g ≃ ProperPaint (induce g (left g cut)) × ProperPaint (induce g (right g cut)) where
  toFun p := (shiftPaint (restrictPaint p.2 (left_sublist g cut).subset) (site cut.1 (port_left ok)) p.1,
    restrictPaint p.2 (right_sublist g cut).subset)
  invFun p := (p.1.val (site cut.1 (port_left ok)),
    mergePaint ok (shiftPaint p.1 (site cut.1 (port_left ok)) (p.2.val (site cut.1 (port_right ok)))) p.2
      (shift_at_root p.1 _ _))
  left_inv p := by
    apply Prod.ext
    · exact shift_at_root _ _ _
    · let inside := restrictPaint p.2 (left_sublist g cut).subset
      let outside := restrictPaint p.2 (right_sublist g cut).subset
      let root : Vertices (induce g (left g cut)) := site cut.1 (port_left ok)
      let otherRoot : Vertices (induce g (right g cut)) := site cut.1 (port_right ok)
      let adjusted := shiftPaint inside root p.1
      have same : shiftPaint adjusted root (outside.val otherRoot) = inside := by
        exact shift_back inside root p.1
      change mergePaint ok (shiftPaint adjusted root (outside.val otherRoot)) outside
        (shift_at_root adjusted root _) = p.2
      exact (merge_left_congr ok same _ rfl).trans (merge_restrict ok p.2 rfl)
  right_inv p := by
    apply Prod.ext
    · let root : Vertices (induce g (left g cut)) := site cut.1 (port_left ok)
      let otherRoot : Vertices (induce g (right g cut)) := site cut.1 (port_right ok)
      let target := p.2.val otherRoot
      change shiftPaint (restrictPaint (mergePaint ok (shiftPaint p.1 root target) p.2
        (shift_at_root p.1 root target)) (left_sublist g cut).subset) root (p.1.val root) = p.1
      rw [restrict_left_merge]
      exact shift_back _ _ _
    · exact restrict_right_merge ok (shift_at_root p.1 (site cut.1 (port_left ok))
        (p.2.val (site cut.1 (port_right ok))))

theorem articulation_count {g : ColourGraph} {cut : Cut} (ok : Valid g cut) :
    3 * (colourings g).card = (colourings (induce g (left g cut))).card * (colourings (induce g (right g cut))).card := by
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using Fintype.card_congr (articulation_colouring_equiv ok)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
