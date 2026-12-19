import ResidualClosedComponentSqueezeEntry
import ResidualSignedChoiceHallCoverageAnchorBinaryTriangleHardness

/-! The first component pass erases the closed source blocks that survive the covering quotient. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents

open Cslib.Logic.PL
open OccurrenceComponentCount (image normalize)
open TwoTerminal (Names localRows mem_local)
open TriangleBarrier (balancedAnchor addBalancedAnchor anchor_padded_shape)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Shape)

set_option maxHeartbeats 1700000

private theorem refined_subset_raw {f : CNF Nat} (shape : HornPair.LinearThree f) :
    SharedPhases.refineRows (table (image f)) ⊆ rawQuotient (normalize f) := by
  let raw := rawQuotient (normalize f)
  let g := PureSweep.prepare raw
  have small (r : Clause Nat) (used : r ∈ g) : 3 ≤ r.length ∧ r.Nodup := by
    have info := linear_quotient_shape shape r ((PureSweep.prepare_sublist raw).subset used)
    exact ⟨info.1.ge,info.2⟩
  change narrow g ⊆ raw
  rw [narrow_fixed_if_ternary small]
  exact (PureSweep.prepare_sublist raw).subset

theorem first_trim_removes_closed_source {f : CNF Nat} (shape : HornPair.LinearThree f)
    {area : Names} {cap : Nat} (size : area.length ≤ cap)
    (closed : ∀ r ∈ localRows f area,∀ l ∈ r,l.1 ∈ area)
    {v : Nat} (kept : v ∈ (ClosedComponentSqueeze.trim cap (SharedPhases.refineRows (table (image f)))).vars) :
    parent (normalize f) v ∉ area := by
  classical
  let src := normalize f
  let g := SharedPhases.refineRows (table (image f))
  let portion := g.distinctVars.filter (fun v => area.contains (parent src v))
  have mem_portion {v : Nat} : v ∈ portion ↔ v ∈ g.distinctVars ∧ parent src v ∈ area := by simp [portion]
  have three : ∀ r ∈ src,r.length = 3 :=
    OccurrenceComponentCount.normalize_three (fun r used => (shape.1 r used).1.le)
  have raw := refined_subset_raw shape
  have names {v : Nat} (hit : v ∈ g.vars) : v ∈ (rawQuotient src).vars := by
    obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp hit
    exact CNF.mem_vars.mpr ⟨r,raw hr,b,used⟩
  have separate : Set.InjOn (parent src) ↑portion.toFinset := by
    intro x hx y hy equal
    have active {w : Nat} (inPart : w ∈ portion.toFinset) : w ∈ (rawQuotient src).vars :=
      names (CNF.mem_distinctVars.mp (mem_portion.mp (List.mem_toFinset.mp inPart)).1)
    exact quotient_parent_injective three (active hx) (active hy) equal
  have contained : portion.toFinset.image (parent src) ⊆ area.toFinset := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (mem_portion.mp (List.mem_toFinset.mp hw)).2
  have short : portion.length ≤ cap := by
    have bound := Finset.card_le_card contained
    rw [Finset.card_image_of_injOn separate,List.toFinset_card_of_nodup ((CNF.nodup_distinctVars g).filter _)] at bound
    exact bound.trans ((List.toFinset_card_le _).trans size)
  have inner (r : Clause Nat) (used : r ∈ localRows g portion) (l : Literal Nat) (hl : l ∈ r) :
      l.1 ∈ portion := by
    obtain ⟨hr,k,hk,whereK⟩ := mem_local.mp used
    obtain ⟨old,inCore,signature⟩ := source_of_quotient_row three (raw hr)
    have before : old ∈ f := (linear_source_recovers shape) ▸ inCore
    have contact : old ∈ localRows f area := mem_local.mpr
      ⟨before,(parent src k.1,k.2),quotient_literal_survives signature hk,(mem_portion.mp whereK).2⟩
    exact mem_portion.mpr ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩),
      closed old contact (parent src l.1,l.2) (quotient_literal_survives signature hl)⟩
  intro atSource
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp kept
  have before : r ∈ g := (ClosedComponentSqueeze.trim_origin hr (List.ne_nil_of_mem hl)).1
  have inside : v ∈ portion := mem_portion.mpr
    ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,before,b,hl⟩),atSource⟩
  exact ClosedComponentSqueeze.trim_removes_closed short inner v inside kept

theorem hard_image_anchor_erased {f : CNF Nat} (shape : Shape f) {cap : Nat} (enough : 9 ≤ cap)
    {v : Nat} (kept : v ∈ (ClosedComponentSqueeze.trim cap
      (SharedPhases.refineRows (table (image (addBalancedAnchor f))))).vars) :
    parent (normalize (addBalancedAnchor f)) v ∉ balancedAnchor.distinctVars := by
  have odd {u : Nat} (hv : u ∈ balancedAnchor.distinctVars) : u % 2 = 1 := by
    have checked : balancedAnchor.distinctVars.all (fun w => decide (w % 2 = 1)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp checked u hv)
  have closed (r : Clause Nat) (used : r ∈ localRows (addBalancedAnchor f) balancedAnchor.distinctVars)
      (l : Literal Nat) (hl : l ∈ r) : l.1 ∈ balancedAnchor.distinctVars := by
    obtain ⟨hr,k,hk,atAnchor⟩ := mem_local.mp used
    rcases List.mem_append.mp (List.mem_dedup.mp hr) with atMain | atBlock
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp atMain
      obtain ⟨⟨u,b⟩,_,rfl⟩ := List.mem_map.mp hk
      have clash := odd atAnchor
      change (2*u) % 2 = 1 at clash
      omega
    · exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,atBlock,l.2,hl⟩)
  exact first_trim_removes_closed_source (anchor_padded_shape shape).1
    ((by decide : balancedAnchor.distinctVars.length ≤ 9).trans enough) closed kept

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents
