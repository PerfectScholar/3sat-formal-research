import ResidualPositiveWitnessCoverageLayout
import ResidualPositiveWitnessTriangleShape
import ResidualClosedComponentProvenance
import ResidualPureSweepLocalBoundary
import ResidualPositiveWitnessCoveringEntry

/-! Relabel the actual covering quotient back to the guarded witness encoding. -/
namespace CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness.Layout

open Cslib.Logic.PL
open SemanticSupport.ParityCatalog (RowsInto)

set_option maxHeartbeats 1200000

private noncomputable def inverseName (f g : CNF Nat) (name : Nat → Nat) (v : Nat) : Nat :=
  if v ∈ g.vars then Function.invFun name v else f.vars.toFinset.sup id + 1 + v

theorem reverse_row_presentation {name : Nat → Nat} {f g : CNF Nat} (inj : Function.Injective name)
    (layout : Relation name f g) (cleanF : ∀ r ∈ f,r.Nodup) (cleanG : ∀ r ∈ g,r.Nodup) :
    ∃ back : Nat → Nat, Function.Injective back ∧
      (∀ v ∈ g.vars, back v ∈ f.vars ∧ name (back v) = v) ∧
      RowsInto f (g.relabel back) ∧ RowsInto (g.relabel back) f := by
  classical
  let back := inverseName f g name
  have inverseOn {v : Nat} (active : v ∈ f.vars) : back (name v) = v := by
    have there := (vars_image layout).mpr ⟨v,active,rfl⟩
    simpa only [back,inverseName,ite_eq_left there] using Function.leftInverse_invFun inj v
  have activeInverse {v : Nat} (active : v ∈ g.vars) : back v ∈ f.vars ∧ name (back v) = v := by
    obtain ⟨x,hx,rfl⟩ := (vars_image layout).mp active
    exact ⟨by rw [inverseOn hx]; exact hx,congrArg name (inverseOn hx)⟩
  have bound {v : Nat} (active : v ∈ g.vars) : back v ≤ f.vars.toFinset.sup id :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr (activeInverse active).1)
  have outside {v : Nat} (off : v ∉ g.vars) : back v = f.vars.toFinset.sup id + 1 + v :=
    ite_eq_right off
  have injective : Function.Injective back := by
    intro x y same
    by_cases hx : x ∈ g.vars <;> by_cases hy : y ∈ g.vars
    · exact ((activeInverse hx).2.symm.trans (congrArg name same)).trans (activeInverse hy).2
    · have small := bound hx
      rw [outside hy] at same
      omega
    · have small := bound hy
      rw [outside hx] at same
      omega
    · rw [outside hx,outside hy] at same
      omega
  have paired {r q : Clause Nat} (hr : r ∈ f) (hq : q ∈ g)
      (layoutRow : (r.map (rename name)).toFinset = q.toFinset) : r.Perm (q.relabel back) := by
    have renamedUnique : (q.relabel back).Nodup := by
      apply (cleanG q hq).map
      rintro ⟨x,b⟩ ⟨y,c⟩ same
      change (back x,b) = (back y,c) at same
      obtain ⟨names,signs⟩ := Prod.mk.inj same
      exact Prod.ext (injective names) signs
    apply List.perm_of_nodup_nodup_toFinset_eq (cleanF r hr) renamedUnique
    have restore {l : Literal Nat} (seen : l ∈ r) : Prod.map back id (rename name l) = l :=
      Prod.ext (inverseOn (CNF.mem_vars.mpr ⟨r,hr,l.2,seen⟩)) rfl
    ext l
    simp only [List.mem_toFinset,Clause.relabel,List.mem_map]
    constructor
    · intro seen
      have found := List.mem_toFinset.mpr (List.mem_map_of_mem (f := rename name) seen)
      rw [layoutRow,List.mem_toFinset] at found
      exact ⟨rename name l,found,restore seen⟩
    · rintro ⟨k,hk,rfl⟩
      have up := List.mem_toFinset.mpr hk
      rw [← layoutRow,List.mem_toFinset] at up
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp up
      exact (restore hw).symm ▸ hw
  refine ⟨back,injective,fun _ h => activeInverse h,?_,?_⟩
  · intro r hr
    obtain ⟨q,hq,rel⟩ := forward_row layout hr
    exact ⟨q.relabel back,List.mem_map_of_mem hq,paired hr hq rel⟩
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨r,hr,rel⟩ := backward_row layout hq
    exact ⟨r,hr,(paired hr hq rel).symm⟩

end CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness.Layout

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Padding (Gadget pad)
open LinearEncoding (original)
open SemanticSupport.ParityCatalog (RowsInto)
open SemanticSupport.NeutralFlood (Fits pinned)
open TwoTerminal.SignedIncidence.PositiveWitness.Layout (reverse_row_presentation)
open ClosedComponentSqueeze.Provenance (From slice mem_slice names_subset)
open ClosedComponentSqueeze.Saturation (result result_exact result_poly)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
  (rawQuotient extendedParent extended_parent_injective quotient_counted_layout sourceCore table table_poly gate raw_gate)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases
  (refineRows refineRows_poly refined_exact)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases
  (linear_quotient_shape linear_source_recovers)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
  (refined_eq_prepared)

set_option maxHeartbeats 1900000

def raw (g : Gadget) (f : CNF Nat) : CNF Nat :=
  rawQuotient (OccurrenceComponentCount.normalize (encode g f))

def decodeName (g : Gadget) (f : CNF Nat) : Nat → Nat :=
  extendedParent (OccurrenceComponentCount.normalize (encode g f))

def coveringCore (g : Gadget) (f : CNF Nat) : CNF Nat :=
  refineRows (table (OccurrenceComponentCount.image (encode g f)))

def residual (g : Gadget) (cap : Nat) (f : CNF Nat) : CNF Nat :=
  ClosedComponentSqueeze.Provenance.Repeated.prepared cap (coveringCore g f)

attribute [local irreducible] raw coveringCore residual

theorem decode_name_injective (g : Gadget) {f : CNF Nat} (valid : f.IsExactThreeDistinct) :
    Function.Injective (decodeName g f) := by
  have shape := (encode_shape g valid).1
  have three : ∀ r ∈ OccurrenceComponentCount.normalize (encode g f),r.length = 3 :=
    OccurrenceComponentCount.normalize_three (fun r hr => (shape.1 r hr).1.le)
  exact extended_parent_injective three

theorem raw_counted_readback (g : Gadget) {f : CNF Nat} (valid : f.IsExactThreeDistinct) :
    TwoTerminal.SignedIncidence.PositiveWitness.Layout.Relation (decodeName g f) (raw g f) (encode g f) := by
  have shape := (encode_shape g valid).1
  let source := OccurrenceComponentCount.normalize (encode g f)
  have three : ∀ r ∈ source,r.length = 3 :=
    OccurrenceComponentCount.normalize_three (fun r hr => (shape.1 r hr).1.le)
  have layout := quotient_counted_layout three
  have recover : sourceCore source = encode g f := linear_source_recovers shape
  rw [recover] at layout
  rw [raw,decodeName]
  exact layout

theorem raw_presented_with_readback (g : Gadget) {f : CNF Nat} (valid : f.IsExactThreeDistinct) :
    ∃ name : Nat → Nat, Function.Injective name ∧
      (∀ v ∈ (encode g f).vars,name v ∈ (raw g f).vars ∧ decodeName g f (name v) = v) ∧
      Presented g f (raw g f) name := by
  have shape := (encode_shape g valid).1
  have termRows : ∀ r ∈ raw g f,r.Nodup := by
    rw [raw]
    exact fun r used => (linear_quotient_shape shape r used).2
  exact reverse_row_presentation (decode_name_injective g valid) (raw_counted_readback g valid)
    termRows (HornPair.linear_unique shape)

theorem raw_presented (g : Gadget) {f : CNF Nat} (valid : f.IsExactThreeDistinct) :
    ∃ name : Nat → Nat, Function.Injective name ∧ Presented g f (raw g f) name := by
  obtain ⟨name,inj,_,shown⟩ := raw_presented_with_readback g valid
  exact ⟨name,inj,shown⟩

theorem covering_core_pure (g : Gadget) {f : CNF Nat} (valid : f.IsExactThreeDistinct) :
    coveringCore g f = PureSweep.prepare (raw g f) := by
  rw [coveringCore,raw]
  exact refined_eq_prepared (encode_shape g valid).1

theorem residual_from_raw (g : Gadget) (cap : Nat) {f : CNF Nat} (valid : f.IsExactThreeDistinct) :
    From (residual g cap f) (raw g f) := by
  rw [residual]
  apply ClosedComponentSqueeze.Provenance.trans
    (ClosedComponentSqueeze.Provenance.Repeated.prepared_from cap (coveringCore g f))
  rw [covering_core_pure g valid]
  exact ClosedComponentSqueeze.Provenance.of_subset (PureSweep.prepare_sublist _).subset

theorem residual_row_nodup {g : Gadget} {cap : Nat} {f : CNF Nat} (valid : f.IsExactThreeDistinct)
    {r : Clause Nat} (used : r ∈ residual g cap f) : r.Nodup := by
  by_cases nil : r = []
  · simp [nil]
  · obtain ⟨q,hq,eq⟩ := residual_from_raw g cap valid r used nil
    rw [raw] at hq
    exact eq.symm ▸ ((linear_quotient_shape (encode_shape g valid).1 q hq).2.filter _)

theorem residual_no_unit {g : Gadget} {cap : Nat} {f : CNF Nat}
    {r : Clause Nat} (used : r ∈ residual g cap f) : r.length ≠ 1 :=
  ClosedComponentSqueeze.Provenance.Repeated.prepared_no_units (by simpa only [residual] using used)

theorem all_pockets_removed {g : Gadget} {cap : Nat} {f : CNF Nat} (valid : f.IsExactThreeDistinct)
    (fits : g.formula.numVars ≤ cap) {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented g f (raw g f) name)
    {s : Site} (seen : s ∈ sites f) :
    port g name s ∉ (residual g cap f).vars ∧
      ∀ v ∈ interior g name s,v ∉ (residual g cap f).vars := by
  obtain ⟨size,_,_,yes,no⟩ := port_pocket inj shown seen fits
  have ⟨gone,privateGone⟩ := PureSweep.normalize_prepare_removes_forced_pocket size yes
    (by simpa only [Bool.not_not] using no)
  have live : (residual g cap f).vars ⊆ (ClosedComponentSqueeze.normalize cap (coveringCore g f)).vars := by
    apply names_subset
    unfold residual ClosedComponentSqueeze.Provenance.Repeated.prepared
    exact ClosedComponentSqueeze.Provenance.trans
      (ClosedComponentSqueeze.Provenance.of_subset (fun _ h => List.mem_dedup.mp ((PureSweep.prepare_sublist _).subset h)))
      (ClosedComponentSqueeze.Provenance.Repeated.result_from cap _)
  rw [covering_core_pure g valid] at live
  exact ⟨fun h => gone (live h),fun v hv h => privateGone v hv (live h)⟩

theorem residual_row_from_source {g : Gadget} {cap : Nat} {f : CNF Nat} (valid : f.IsExactThreeDistinct)
    (fits : g.formula.numVars ≤ cap) {name : Nat → Nat}
    (inj : Function.Injective name) (shown : Presented g f (raw g f) name)
    {r : Clause Nat} (used : r ∈ residual g cap f) :
    r = [] ∨ (∃ p ∈ f.zipIdx,r.Perm (slice (residual g cap f) ((core p).relabel name))) ∨
      ∃ s ∈ sites f,r.Perm ((Witness.bareLink s).relabel name) := by
  by_cases nil : r = []
  · exact .inl nil
  let rest := residual g cap f
  obtain ⟨q,hq,same⟩ := residual_from_raw g cap valid r used nil
  obtain ⟨printed,hp,perm⟩ := shown.1 q hq
  obtain ⟨source,hs,rfl⟩ := List.mem_map.mp hp
  have traced : r.Perm (slice rest (source.relabel name)) :=
    same.symm ▸ perm.filter (fun (l : Literal Nat) => rest.vars.contains l.1)
  rcases List.mem_append.mp hs with inSkeleton | inPad
  · rcases List.mem_append.mp inSkeleton with inCore | inLink
    · obtain ⟨p,listed,rfl⟩ := List.mem_map.mp inCore
      exact .inr (.inl ⟨p,listed,traced⟩)
    · obtain ⟨s,listed,rfl⟩ := List.mem_map.mp inLink
      have off := (all_pockets_removed valid fits inj shown listed).1
      have noGuard : slice rest ((link g s).relabel name) = slice rest ((Witness.bareLink s).relabel name) := by
        have erased : rest.vars.contains (port g name s) = false :=
          Bool.eq_false_iff.mpr (fun h => off (List.contains_iff_mem.mp h))
        unfold slice
        change ([(name (copy s),false),(name (original (reads s).1),(reads s).2),(port g name s,g.port.2)] :
          Clause Nat).filter (fun l => rest.vars.contains l.1) =
          ([(name (copy s),false),(name (original (reads s).1),(reads s).2)] :
            Clause Nat).filter (fun l => rest.vars.contains l.1)
        simp only [List.filter_cons,List.filter_nil,erased,Bool.false_eq_true,ite_false]
      rw [noGuard] at traced
      have subset : (slice rest ((Witness.bareLink s).relabel name)).Sublist ((Witness.bareLink s).relabel name) :=
        List.filter_sublist
      have atleast : 2 ≤ r.length := by
        have pos := List.length_pos_of_ne_nil nil
        have notUnit := ClosedComponentSqueeze.Provenance.Repeated.prepared_no_units
          (by simpa only [residual] using used)
        omega
      have upper : ((Witness.bareLink s).relabel name).length = 2 := rfl
      have sizes := subset.length_le
      have full : (slice rest ((Witness.bareLink s).relabel name)).length =
          ((Witness.bareLink s).relabel name).length := by
        have sameLength := traced.length_eq
        omega
      exact .inr (.inr ⟨s,listed,traced.trans (List.Perm.of_eq (subset.eq_of_length full))⟩)
  · obtain ⟨s,listed,inPad⟩ := List.mem_flatMap.mp inPad
    obtain ⟨l,onRow⟩ := List.exists_mem_of_ne_nil _ nil
    have lookup := mem_slice.mp (traced.mem_iff.mp onRow)
    have disappears := all_pockets_removed valid fits inj shown listed
    exact ((rename_member_pad inPad lookup.1).elim
      (fun interior => disappears.2 _ interior lookup.2) (fun eq => disappears.1 (eq ▸ lookup.2))).elim

private theorem encoded_gate (g : Gadget) {f : CNF Nat} (valid : f.IsExactThreeDistinct) :
    gate (OccurrenceComponentCount.image (encode g f)) (table (OccurrenceComponentCount.image (encode g f))) =
      true := by
  have widths : ∀ r ∈ OccurrenceComponentCount.normalize (encode g f),r.length = 3 :=
    OccurrenceComponentCount.normalize_three (fun r used => ((encode_shape g valid).1.1 r used).1.le)
  exact raw_gate widths

theorem residual_exact (g : Gadget) (cap : Nat) {f : CNF Nat} (valid : f.IsExactThreeDistinct) :
    (residual g cap f).Satisfiable ↔ f.Satisfiable := by
  let core := coveringCore g f
  let fixed := result cap (ClosedComponentSqueeze.normalize cap core)
  have sameDedup : (show CNF Nat from fixed.dedup).Satisfiable ↔ fixed.Satisfiable :=
    exists_congr (fun _ => by rw [WidthThreeProjection.dedup_eval])
  rw [residual,ClosedComponentSqueeze.Provenance.Repeated.prepared]
  exact (PureSweep.prepare_sat fixed.dedup).trans (sameDedup.trans
    ((result_exact cap _).1.trans ((ClosedComponentSqueeze.normalize_sat cap core).trans
      ((show (coveringCore g f).Satisfiable ↔ _ from by rw [coveringCore]; exact refined_exact (encoded_gate g valid)).trans
        ((OccurrenceComponentCount.image_exact _).trans
        (encode_exact g (fun r hr => (valid r hr).1)))))))

attribute [local irreducible] refineRows table OccurrenceComponentCount.image encode in
theorem covering_core_poly (g : Gadget) : ComputableInPolyTime (coveringCore g) encCNF encCNF := by
  have reduced := (refineRows_poly.comp table_poly).comp (OccurrenceComponentCount.image_poly.comp (encode_poly g))
  exact reduced.of_enc_eq (fun f => by rw [coveringCore]; rfl)

attribute [local irreducible] ClosedComponentSqueeze.normalize result PureSweep.prepare in
theorem residual_poly (g : Gadget) (cap : Nat) : ComputableInPolyTime (residual g cap) encCNF encCNF := by
  have fixed := (result_poly cap).comp ((ClosedComponentSqueeze.normalize_poly cap).comp (covering_core_poly g))
  have all := PureSweep.prepare_poly.comp ((AutarkyProfile.dedup_poly BatchBinary.encRow).comp fixed)
  exact all.of_enc_eq (fun f => by rw [residual,ClosedComponentSqueeze.Provenance.Repeated.prepared]; rfl)

theorem residual_width (g : Gadget) (cap : Nat) {f : CNF Nat} (valid : f.IsExactThreeDistinct)
    (fits : g.formula.numVars ≤ cap) : ∀ r ∈ residual g cap f,r.length ≤ 3 := by
  obtain ⟨name,inj,presented⟩ := raw_presented g valid
  intro r used
  rcases residual_row_from_source valid fits inj presented used with rfl | ⟨p,_,shape⟩ | ⟨s,_,shape⟩
  · decide
  · rw [shape.length_eq]
    exact (List.length_filter_le ..).trans (show ((core p).relabel name).length ≤ 3 from le_rfl)
  · rw [shape.length_eq]
    exact (by decide : 2 ≤ 3)

def hardResidual (g : Gadget) (f : CNF Nat) : CNF Nat :=
  residual g g.formula.numVars (Barrier.source f)

theorem hard_residual_exact (g : Gadget) (f : CNF Nat) :
    (hardResidual g f).Satisfiable ↔ f ∈ EUThreeSAT :=
  (residual_exact g _ (Barrier.source_shape f).1).trans (Barrier.source_exact f)

theorem hard_residual_poly (g : Gadget) : ComputableInPolyTime (hardResidual g) encCNF encCNF :=
  (residual_poly g _).comp Barrier.source_poly

theorem P_eq_NP_of_hard_residual_solver (g : Gadget) (solve : CNF Nat → Bool)
    (runtime : ComputableInPolyTime solve encCNF encBool)
    (exact : ∀ f,solve (hardResidual g f) = true ↔ (hardResidual g f).Satisfiable)
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  have solves : EUThreeSAT ∈ P encCNF :=
    mem_P.mpr ⟨solve ∘ hardResidual g,runtime.comp (hard_residual_poly g),
      fun f => ((exact f).trans (hard_residual_exact g f)).symm⟩
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P solves enc

local notation "oldCoreDecision" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.decideCore
local notation "oldFinish" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.finish
local notation "coveringAttempt" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Witnesses.attempt

theorem covering_attempt_uses_residual {g : Gadget} {cap : Nat} {f : CNF Nat} (valid : f.IsExactThreeDistinct)
    (early : oldCoreDecision (coveringCore g f) = none)
    (once : oldFinish (ClosedComponentSqueeze.normalize cap (coveringCore g f)) = none)
    (fixed : oldFinish (result cap (ClosedComponentSqueeze.normalize cap (coveringCore g f))) = none) :
    coveringAttempt cap (OccurrenceComponentCount.image (encode g f)) =
      oldFinish (TwoTerminal.SignedIncidence.PositiveWitness.project (residual g cap f)) := by
  rw [CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Witnesses.attempt,
    ite_eq_left (encoded_gate g valid),← coveringCore,residual]
  exact CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation.ClosedComponents.Witnesses.decide_core_projects_fixed early once fixed

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage
