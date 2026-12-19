import ResidualColourOnePortPeelRun
import ResidualColourDegreeAttachmentHardness

namespace CanonicalResidual.ColourApexFold.OnePortPeel

open DegreeAttachment (attach width private_adjacent localNames mem_localNames listed_image
  image_injective decode_image_local)

private theorem run_link {g : Graph} (scope : PairQuotient.ScopedEdges g) {a b : Nat}
    (ha : a ∈ (run g).1) (hb : b ∈ (run g).1) : adjacent (run g) a b = adjacent g a b := by
  have adjacentInduced := induced_adjacent (g := g) ha hb
  rw [← run_induced scope] at adjacentInduced
  exact adjacentInduced

theorem strip_private {g upstream : Graph} {d : Nat} (baseScope : SquareParityPadding.Scoped g)
    (scope : PairQuotient.ScopedEdges upstream) (names : upstream.1 = (attach d g).1)
    (edges : ∀ x ∈ upstream.1,∀ y ∈ upstream.1,adjacent upstream x y = adjacent (attach d g) x y) :
    (run upstream).1 ⊆ g.1 := by
  let h := run upstream
  have parent {x : Nat} (listed : x ∈ h.1) : x ∈ upstream.1 := (run_within upstream).1.subset listed
  have same {x y : Nat} (hx : x ∈ h.1) (hy : y ∈ h.1) : adjacent h x y = adjacent (attach d g) x y :=
    (run_link scope hx hy).trans (edges x (parent hx) y (parent hy))
  intro x used
  have xPadded : x ∈ (attach d g).1 := names ▸ parent used
  obtain ⟨v,hv,i,hi,view⟩ := listed_image xPadded
  by_cases root : i = 0
  · simpa only [view,root,DegreeAttachment.image_root] using hv
  let r := (localNames g d v).filter h.1.contains
  let port : Option Nat := if v ∈ h.1 then some v else none
  have privateIn : x ∈ r := by
    apply List.mem_filter.mpr
    exact ⟨mem_localNames.mpr ⟨i,by omega,hi,view⟩,List.contains_iff_mem.mpr used⟩
  have member (y : Nat) (hy : y ∈ r) : y ∈ h.1 ∧ ∃ j,0 < j ∧ j < width d ∧
      y = DegreeAttachment.image g d v j := by
    obtain ⟨template,present⟩ := List.mem_filter.mp hy
    exact ⟨List.contains_iff_mem.mp present,mem_localNames.mp template⟩
  have enclosed : Enclosed h port r := by
    refine ⟨List.ne_nil_of_mem privateIn,fun y hy => (member y hy).1,?_,?_⟩
    · intro y atPort
      by_cases existsRoot : v ∈ h.1
      · have sameRoot : v = y := by simpa [port,existsRoot] using atPort
        subst y
        refine ⟨existsRoot,fun impossible => ?_⟩
        obtain ⟨j,positive,_,eq⟩ := (member v impossible).2
        have lower := DegreeAttachment.image_high (g := g) (d := d) (root := v) (by omega : j ≠ 0)
        exact (Nat.not_le_of_gt (ApexLift.below_bound hv)) (eq.symm ▸ lower)
      · simp [port,existsRoot] at atPort
    · intro a ha b hb edge
      obtain ⟨inH,j,positive,small,aEq⟩ := member a ha
      have link : adjacent (attach d g) (DegreeAttachment.image g d v j) b = true := by
        rw [← aEq,← same inH hb]
        exact edge
      obtain ⟨k,hk,_,bEq⟩ := private_adjacent baseScope small (by omega) link
      by_cases isRoot : k = 0
      · have eq : b = v := by simpa only [isRoot,DegreeAttachment.image_root] using bEq
        have liveRoot : v ∈ h.1 := eq ▸ hb
        exact .inl (by rw [eq]; exact ite_eq_left liveRoot)
      · exact .inr (List.mem_filter.mpr
          ⟨mem_localNames.mpr ⟨k,by omega,hk,bEq⟩,List.contains_iff_mem.mpr hb⟩)
  have bipartite : Colourable (induce h r) 2 := by
    let colour (y : Nat) : Fin 2 := if DegreeAttachment.encodedLocal g d y < DegreePaddingTemplate.span d then 0 else 1
    refine ⟨colour,?_⟩
    intro a ha b hb edge
    obtain ⟨aH,j,jPositive,jSmall,rfl⟩ := member a ha
    obtain ⟨bH,k,kPositive,kSmall,rfl⟩ := member b hb
    have parentLink := (same aH bH).symm.trans ((induced_adjacent (g := h) ha hb).symm.trans edge)
    obtain ⟨m,hm,link,sameImage⟩ := private_adjacent baseScope jSmall (by omega) parentLink
    obtain rfl := image_injective hv kSmall hm sameImage
    have jPrivate : j ≠ 0 := by omega
    have kPrivate : k ≠ 0 := by omega
    simp only [colour,decode_image_local jPrivate jSmall,decode_image_local kPrivate kSmall]
    rcases DegreePaddingTemplate.adj_cross link with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · simp [lo,Nat.not_lt_of_ge hi]
    · simp [lo,Nat.not_lt_of_ge hi]
  exact (run_exhausted upstream enclosed bipartite).elim

theorem normalized_attachment_residual {g : Graph} (scope : SquareParityPadding.Scoped g) (d : Nat) :
    let input := PairQuotient.normalize (attach d g)
    let out := run input
    out.1 ⊆ g.1 ∧ (∀ a ∈ out.1,∀ b ∈ out.1,adjacent out a b = adjacent g a b) ∧
      (Colourable out 3 ↔ Colourable g 3) := by
  let input := PairQuotient.normalize (attach d g)
  let out := run input
  have inputScope := PairQuotient.normalize_scoped (attach d g)
  have inputNames : input.1 = (attach d g).1 := rfl
  have inputEdges : ∀ a ∈ input.1,∀ b ∈ input.1,adjacent input a b = adjacent (attach d g) a b :=
    fun _ ha _ hb => PairQuotient.normalize_adjacent (g := attach d g) ha hb
  have subset : out.1 ⊆ g.1 := strip_private scope inputScope inputNames inputEdges
  refine ⟨subset,?_,(run_exact input).trans ((PairQuotient.normalize_exact _ 3).trans (DegreeAttachment.attach_exact scope))⟩
  intro a ha b hb
  have h0 := run_link inputScope ha hb
  have h1 := inputEdges a ((run_within input).1.subset ha) b ((run_within input).1.subset hb)
  have h2 := Bool.eq_iff_iff.mpr
    (DegreeAttachment.old_adjacent_exact (d := d) (ApexLift.below_bound (subset ha)) (ApexLift.below_bound (subset hb)))
  exact h0.trans (h1.trans h2)

theorem joint_fixed_attachments_peeled (cap : Nat) (g : DegreeAttachment.InputGraph) :
    let out := run (DegreeAttachment.embed cap g)
    out.1 ⊆ (DegreeAttachment.base g).1 ∧ (Colourable out 3 ↔ g ∈ Cslib.Complexity.ThreeColoring) := by
  obtain ⟨names,_,exact'⟩ := normalized_attachment_residual (DegreeAttachment.base_scoped g) (cap+2)
  exact ⟨names,exact'.trans (DegreeAttachment.base_exact g)⟩

theorem normalized_attachment_names_sublist {g : Graph} (scope : SquareParityPadding.Scoped g) (d : Nat) :
    (run (PairQuotient.normalize (attach d g))).1.Sublist g.1 := by
  let input := PairQuotient.normalize (attach d g)
  let out := run input
  let low (v : Nat) : Bool := decide (v < ApexLift.bound g)
  have keptOriginal : out.1 ⊆ g.1 := (normalized_attachment_residual scope d).1
  have outFilter : out.1.filter low = out.1 := List.filter_eq_self.mpr
    (fun v hit => decide_eq_true (ApexLift.below_bound (keptOriginal hit)))
  have sourceFilter : g.1.filter low = g.1 := List.filter_eq_self.mpr
    (fun v hit => decide_eq_true (ApexLift.below_bound hit))
  have noPrivate : (g.1.flatMap (localNames g d)).filter low = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x included
    obtain ⟨fromCopy,passed⟩ := List.mem_filter.mp included
    obtain ⟨root,_,privateIn⟩ := List.mem_flatMap.mp fromCopy
    obtain ⟨j,positive,_,eq⟩ := mem_localNames.mp privateIn
    have upper : x < ApexLift.bound g := of_decide_eq_true passed
    exact (Nat.not_le_of_gt upper) (eq.symm ▸ DegreeAttachment.image_high (by omega : j ≠ 0))
  have inputFilter : input.1.filter low = g.1 := by
    change (g.1 ++ g.1.flatMap (localNames g d)).filter low = g.1
    rw [List.filter_append,sourceFilter,noPrivate,List.append_nil]
  have kept := (run_within input).1.filter low
  rwa [outFilter,inputFilter] at kept

theorem private_entries_saved {g : Graph} (scope : SquareParityPadding.Scoped g) (d : Nat) :
    let input := PairQuotient.normalize (attach d g)
    (run input).1.length + g.1.length*(width d-1) ≤ input.1.length := by
  have smaller := (normalized_attachment_names_sublist scope d).length_le
  change (run (PairQuotient.normalize (attach d g))).1.length + _ ≤ (attach d g).1.length
  rw [(DegreeAttachment.attach_dimensions d g).1]
  exact Nat.add_le_add_right smaller _

private def cycleTail : Graph := ([0,1,2,3],[(0,1),(1,2),(2,3),(3,0)])

private def oddTail : Graph := (cycleTail.1,cycleTail.2 ++ [(1,3)])

theorem even_tail_found : atPort cycleTail (some 0) = some [1,2,3] := by decide +kernel

theorem odd_tail_unavailable : atPort oddTail (some 0) = none := by decide +kernel

end CanonicalResidual.ColourApexFold.OnePortPeel
