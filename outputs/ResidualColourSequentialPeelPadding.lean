import ResidualColourSequentialPeel
import ResidualColourOnePortPeelAttachment
import ResidualColourTwoPortDiscoveryPadding

namespace CanonicalResidual.ColourApexFold.SequentialPeel

open LargeGirthPadding (pad names)
open SquareParityPadding (Scoped Loopless original)
open TwoPortProjection.Discovery (locate locate_from_at_most_two padded_tile_enclosed)

theorem trace_enclosed {g h : Graph} (scope : Scoped g) (loopless : Loopless g)
    (inside : h.1 ⊆ (pad g).1)
    (preserved : ∀ a ∈ h.1,∀ b ∈ h.1,adjacent h a b = adjacent (pad g) a b)
    {i : Nat} (hi : i < g.2.length) :
    let r := (names g i).filter h.1.contains
    let ports := original g i
    r.length ≤ 21 ∧ r ⊆ h.1 ∧
      (∀ x ∈ r,∀ y ∈ h.1,adjacent h x y = true → y ∈ [ports.1,ports.2] ∨ y ∈ r) := by
  let trace := (names g i).filter h.1.contains
  have full := padded_tile_enclosed scope loopless hi
  have count : trace.length ≤ 21 := (List.length_filter_le _ _).trans (by simp [names])
  refine ⟨count,fun x hx => List.contains_iff_mem.mp (List.mem_filter.mp hx).2,?_⟩
  intro x hx y hy link
  obtain ⟨old,visible⟩ := List.mem_filter.mp hx
  have listed : x ∈ h.1 := List.contains_iff_mem.mp visible
  have originalLink := (preserved x listed y hy).symm.trans link
  have normLink := (PairQuotient.normalize_adjacent (g := pad g) (inside listed) (inside hy)).trans originalLink
  rcases full.isolated x old y (inside hy) normLink with first | second | privateY
  · exact .inl (List.mem_cons.mpr (.inl first))
  · exact .inl (List.mem_cons.mpr (.inr (List.mem_singleton.mpr second)))
  · exact .inr (List.mem_filter.mpr ⟨privateY,List.contains_iff_mem.mpr hy⟩)

theorem restriction_offers_of_private {g h : Graph} {cap : Nat} (scope : Scoped g) (loopless : Loopless g)
    (inside : h.1 ⊆ (pad g).1)
    (preserved : ∀ a ∈ h.1,∀ b ∈ h.1,adjacent h a b = adjacent (pad g) a b)
    (many : 2 < h.1.dedup.length) (budget : 21 ≤ cap)
    {x : Nat} (used : x ∈ h.1) (privateX : x ∉ g.1) : locate cap h ≠ none := by
  obtain ⟨i,hi,xName⟩ := List.mem_flatMap.mp ((List.mem_append.mp (inside used)).resolve_left privateX)
  have iSmall := List.mem_range.mp hi
  obtain ⟨size,live,closed⟩ := trace_enclosed scope loopless inside preserved iSmall
  have nonempty : (List.filter h.1.contains (names g i)) ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.mpr ⟨xName,List.contains_iff_mem.mpr used⟩)
  exact locate_from_at_most_two (boundary := [(original g i).1,(original g i).2])
    many nonempty (size.trans budget) live (Nat.le_refl 2) closed

theorem fixed_restriction_has_no_private {g h : Graph} {cap : Nat} (scope : Scoped g) (loopless : Loopless g)
    (inside : h.1 ⊆ (pad g).1)
    (preserved : ∀ a ∈ h.1,∀ b ∈ h.1,adjacent h a b = adjacent (pad g) a b)
    (many : 2 < h.1.dedup.length) (budget : 21 ≤ cap)
    (fixed : TwoPortProjection.Discovery.step cap h = some h) : h.1 ⊆ g.1 := by
  intro x used
  by_contra missing
  exact restriction_offers_of_private scope loopless inside preserved many budget used missing
    ((TwoPortProjection.Discovery.step_fixed_iff cap h).mp fixed)

theorem replay_first_residual_has_offer {padCap cap : Nat} (g : DegreeAttachment.InputGraph)
    (budget : 21 ≤ cap)
    (many : 2 < (OnePortPeel.run (DegreeAttachment.embed padCap g)).1.dedup.length)
    {x : Nat} (used : x ∈ (OnePortPeel.run (DegreeAttachment.embed padCap g)).1)
    (privateX : x ∉ (SquareParityPadding.fromStandard g).1) :
    locate cap (PairQuotient.normalize (OnePortPeel.run (DegreeAttachment.embed padCap g))) ≠ none := by
  let source := SquareParityPadding.fromStandard g
  let h := OnePortPeel.run (DegreeAttachment.embed padCap g)
  have ⟨inside,preserved,_⟩ := OnePortPeel.normalized_attachment_residual (DegreeAttachment.base_scoped g) (padCap+2)
  have links : ∀ a ∈ h.1,∀ b ∈ h.1,adjacent (PairQuotient.normalize h) a b = adjacent (pad source) a b := by
    intro a ha b hb
    exact (PairQuotient.normalize_adjacent (g := h) ha hb).trans (preserved a ha b hb)
  exact restriction_offers_of_private (h := PairQuotient.normalize h)
    (SquareParityPadding.fromStandard_scoped g) (SquareParityPadding.fromStandard_loopless g)
    inside links many budget used privateX

theorem replay_strict_if_private {padCap cap : Nat} (g : DegreeAttachment.InputGraph)
    (budget : 21 ≤ cap)
    {x : Nat} (used : x ∈ (OnePortPeel.run (DegreeAttachment.embed padCap g)).1)
    (privateX : x ∉ (SquareParityPadding.fromStandard g).1)
    {h : Graph} (found : run cap (DegreeAttachment.embed padCap g) = some h) (nonterminal : h ≠ emptyGraph) :
    h.1.length < (OnePortPeel.run (DegreeAttachment.embed padCap g)).1.length := by
  let first := OnePortPeel.run (DegreeAttachment.embed padCap g)
  obtain ⟨path,many⟩ := run_nonterminal found nonterminal
  have subset : h.1.dedup ⊆ first.1.dedup := by
    intro v proper
    exact List.mem_dedup.mpr ((TwoPortProjection.Discovery.run_names_sublist path).subset (List.mem_dedup.mp proper))
  have firstMany := many.trans_le ((List.nodup_dedup h.1).length_le_of_subset subset)
  exact TwoPortProjection.Discovery.run_strict_from_offer
    (replay_first_residual_has_offer g budget firstMany used privateX) path

private def duplicateNames : Graph := ([8,3,8,3,8],[(8,3)])

theorem two_distinct_with_duplicates : finish duplicateNames = some emptyGraph := by decide +kernel

theorem same_names_with_loop : finish (duplicateNames.1,(3,3)::duplicateNames.2) = none := by decide +kernel

end CanonicalResidual.ColourApexFold.SequentialPeel
