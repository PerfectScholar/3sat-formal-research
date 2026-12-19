import ResidualPositiveWitnessActualCoverageShape
import ResidualEncodingWitnessCounts

/-! Read witness ownership through the actual fixed point, coalescing any repeated printed row. -/
namespace CanonicalResidual.ClosedComponentSqueeze.Provenance

open Cslib.Logic.PL

theorem occurrences_le {g f : CNF Nat} (traces : From g f) (unique : g.Nodup) (l : Literal Nat) :
    AutarkyProfile.occurrences g l ≤ AutarkyProfile.occurrences f l := by
  let touches (r : Clause Nat) := r.contains l
  have covered : g.filter touches ⊆ (f.filter touches).map (slice g) := by
    intro r hr
    obtain ⟨present,onRow⟩ := List.mem_filter.mp hr
    have used := List.contains_iff_mem.mp onRow
    obtain ⟨q,hq,eq⟩ := traces r present (List.ne_nil_of_mem used)
    exact List.mem_map.mpr
      ⟨q,List.mem_filter.mpr ⟨hq,List.contains_iff_mem.mpr (mem_slice.mp (eq ▸ used)).1⟩,eq.symm⟩
  simpa only [AutarkyProfile.occurrences,List.length_map] using (unique.filter touches).length_le_of_subset covered

end CanonicalResidual.ClosedComponentSqueeze.Provenance

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage

open Cslib.Logic.PL
open Padding (Gadget)
open LinearEncoding (original)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.Witness
  (bareLink copies_distinct copies_odd source_even core_slot encoding_copy_count)
open TwoTerminal.SignedIncidence (inside eligible)
open TwoTerminal.SignedIncidence.PositiveWitness (target_exact)
open ClosedComponentSqueeze.Provenance (slice mem_slice occurrences_le)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
  (extended_parent_injective quotient_counted_layout sourceCore)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases
  (linear_source_recovers)

set_option maxHeartbeats 1500000
local notation "marked" => TwoTerminal.SignedIncidence.PositiveWitness.targets

theorem live_signed_count {g : Gadget} {f : CNF Nat} (valid : f.IsExactThreeDistinct)
    {name : Nat → Nat} (readback : ∀ v ∈ (encode g f).vars,decodeName g f (name v) = v)
    {s : Site} (hs : s ∈ sites f) (b : Bool) :
    AutarkyProfile.occurrences (raw g f) (name (copy s),b) = 1 := by
  have live : copy s ∈ (encode g f).vars := CNF.mem_vars.mpr
    ⟨link g s,List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hs)),false,List.mem_cons_self⟩
  have counts := TwoTerminal.SignedIncidence.PositiveWitness.Layout.count_relabel
    (decode_name_injective g valid) (raw_counted_readback g valid) (name (copy s),b)
  change AutarkyProfile.occurrences (encode g f)
    (decodeName g f (name (copy s)),b) = AutarkyProfile.occurrences (raw g f) (name (copy s),b) at counts
  rw [readback _ live,encoding_copy_count g hs b] at counts
  exact counts.symm

private theorem residual_nodup (g : Gadget) (cap : Nat) (f : CNF Nat) : (residual g cap f).Nodup := by
  unfold residual ClosedComponentSqueeze.Provenance.Repeated.prepared
  exact (List.nodup_dedup _).sublist (PureSweep.prepare_sublist _)

theorem residual_both (g : Gadget) (cap : Nat) (f : CNF Nat) :
    PureSweep.BothSigns (residual g cap f) :=
  PureSweep.prepare_both _

attribute [local irreducible] residual raw coveringCore encode

theorem residual_copy_eligible {g : Gadget} {cap : Nat} {f : CNF Nat} (valid : f.IsExactThreeDistinct)
    {name : Nat → Nat} (readback : ∀ v ∈ (encode g f).vars,decodeName g f (name v) = v)
    {s : Site} (hs : s ∈ sites f) (live : name (copy s) ∈ (residual g cap f).vars) :
    name (copy s) ∈ inside (residual g cap f) := by
  let remaining := residual g cap f
  have count (b : Bool) : AutarkyProfile.occurrences remaining (name (copy s),b) = 1 := by
    have upper := occurrences_le (residual_from_raw g cap valid) (residual_nodup g cap f) (name (copy s),b)
    rw [live_signed_count valid readback hs b] at upper
    obtain ⟨r,hr,hl⟩ := residual_both g cap f _ live b
    have lower : 0 < AutarkyProfile.occurrences remaining (name (copy s),b) :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hr,List.contains_iff_mem.mpr hl⟩)
    exact Nat.le_antisymm upper lower
  apply List.mem_filter.mpr
  refine ⟨CNF.mem_distinctVars.mpr live,?_⟩
  change ((AutarkyProfile.occurrences remaining (name (copy s),false) == 1) &&
    (AutarkyProfile.occurrences remaining (name (copy s),true) == 1)) = true
  rw [count false,count true]
  rfl

private theorem retagged_marker {name : Nat → Nat} (inj : Function.Injective name) {x : Nat} {b : Bool}
    {r : Clause Nat} (hit : (name x,b) ∈ r.relabel name) : (x,b) ∈ r := by
  obtain ⟨⟨y,c⟩,seen,equal⟩ := List.mem_map.mp hit
  change (name y,c) = (name x,b) at equal
  obtain ⟨same,bit⟩ := Prod.mk.inj equal
  exact (Prod.ext (inj same) bit : (y,c) = (x,b)) ▸ seen

private theorem marker_on_relay {f : CNF Nat} {s t : Site} (hs : s ∈ sites f) (ht : t ∈ sites f)
    {b : Bool} (hit : (copy s,b) ∈ bareLink t) : s = t ∧ b = false := by
  simp only [bareLink,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with same | other
  · exact ⟨copies_distinct hs ht (congrArg Prod.fst same),congrArg Prod.snd same⟩
  · have parity : copy s % 2 = original (reads t).1 % 2 := congrArg (· % 2) (congrArg Prod.fst other)
    rw [copies_odd,source_even] at parity
    contradiction

theorem positive_marker_in_center {g : Gadget} {cap : Nat} {f : CNF Nat} (valid : f.IsExactThreeDistinct)
    (fits : g.formula.numVars ≤ cap) {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented g f (raw g f) name)
    {s : Site} (hs : s ∈ sites f) {r : Clause Nat} (used : r ∈ residual g cap f)
    (hit : (name (copy s),true) ∈ r) :
    r.Perm (slice (residual g cap f) ((core s.1).relabel name)) := by
  rcases residual_row_from_source valid fits inj shown used with rfl | ⟨p,hp,perm⟩ | ⟨t,ht,perm⟩
  · exact (List.not_mem_nil hit).elim
  · have inCore := retagged_marker inj (mem_slice.mp (perm.mem_iff.mp hit)).1
    obtain ⟨j,hj,eq⟩ := core_slot inCore
    have same := copies_distinct hs (site_mem.mpr ⟨hp,hj⟩) (congrArg Prod.fst eq)
    have center : s.1 = p := congrArg Prod.fst same
    rwa [center]
  · have off := (marker_on_relay hs ht (retagged_marker inj (perm.mem_iff.mp hit))).2
    contradiction

theorem negative_marker_in_relay {g : Gadget} {cap : Nat} {f : CNF Nat} (valid : f.IsExactThreeDistinct)
    (fits : g.formula.numVars ≤ cap) {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented g f (raw g f) name)
    {s : Site} (hs : s ∈ sites f) {r : Clause Nat} (used : r ∈ residual g cap f)
    (hit : (name (copy s),false) ∈ r) :
    r.Perm ((bareLink s).relabel name) := by
  rcases residual_row_from_source valid fits inj shown used with rfl | ⟨p,_,perm⟩ | ⟨t,ht,perm⟩
  · exact (List.not_mem_nil hit).elim
  · obtain ⟨_,_,eq⟩ := core_slot (retagged_marker inj (mem_slice.mp (perm.mem_iff.mp hit)).1)
    exact (Bool.false_ne_true (congrArg Prod.snd eq)).elim
  · have same := (marker_on_relay hs ht (retagged_marker inj (perm.mem_iff.mp hit))).1
    exact same.symm ▸ perm

theorem selected_are_live_copies {g : Gadget} {cap : Nat} {f : CNF Nat} (valid : f.IsExactThreeDistinct)
    (fits : g.formula.numVars ≤ cap) {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented g f (raw g f) name)
    (readback : ∀ v ∈ (encode g f).vars,decodeName g f (name v) = v) {v : Nat} :
    v ∈ marked (residual g cap f) ↔
      ∃ s ∈ sites f,v = name (copy s) ∧ v ∈ (residual g cap f).vars := by
  constructor
  · intro chosen
    obtain ⟨_,r,hr,positive,hit⟩ := target_exact.mp chosen
    have alive := CNF.mem_vars.mpr ⟨r,hr,true,hit⟩
    rcases residual_row_from_source valid fits inj shown hr with rfl | ⟨p,hp,perm⟩ | ⟨s,_,perm⟩
    · exact (List.not_mem_nil hit).elim
    · obtain ⟨l,hl,eq⟩ := List.mem_map.mp (mem_slice.mp (perm.mem_iff.mp hit)).1
      obtain ⟨j,hj,rfl⟩ := core_slot hl
      exact ⟨(p,j),site_mem.mpr ⟨hp,hj⟩,(congrArg Prod.fst eq).symm,alive⟩
    · exact (Bool.false_ne_true (positive (name (copy s),false) (perm.mem_iff.mpr List.mem_cons_self))).elim
  · rintro ⟨s,hs,rfl,alive⟩
    obtain ⟨r,hr,hit⟩ := residual_both g cap f _ alive true
    have view := positive_marker_in_center valid fits inj shown hs hr hit
    refine target_exact.mpr ⟨residual_copy_eligible valid readback hs alive,r,hr,?_,hit⟩
    intro l onRow
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (mem_slice.mp (view.mem_iff.mp onRow)).1
    obtain ⟨j,hj,rfl⟩ := core_slot hk
    rfl

theorem source_name_unselected {g : Gadget} {cap : Nat} {f : CNF Nat} (valid : f.IsExactThreeDistinct)
    (fits : g.formula.numVars ≤ cap) {name : Nat → Nat} (inj : Function.Injective name)
    (shown : Presented g f (raw g f) name)
    (readback : ∀ v ∈ (encode g f).vars,decodeName g f (name v) = v) (w : Nat) :
    name (original w) ∉ marked (residual g cap f) := by
  intro wrong
  obtain ⟨s,_,equal,_⟩ := (selected_are_live_copies valid fits inj shown readback).mp wrong
  have incompatible : original w % 2 = copy s % 2 := congrArg (· % 2) (inj equal)
  rw [copies_odd,source_even] at incompatible
  contradiction

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage
