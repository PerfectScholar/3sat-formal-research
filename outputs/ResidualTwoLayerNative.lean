import ResidualTwoLayerRecovery
import ResidualFenceLinksNative
import ResidualGuardAlignmentNative
import ResidualUniqueAutarkyNative

/-! The inner and outer repairs compile together, including unsuccessful trials. -/
namespace CanonicalResidual.TwoLayerRecovery

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AutarkyProfile.UniqueBlocks

private abbrev encNames := encList encNat
private abbrev encTrial := encPair encCNF encNames

theorem certifiedPair_poly : ComputableInPolyTime certifiedPair encCNF encNames := by
  have first := GuardAlignment.certified_poly
  have rest := UniformAutarky.erase_poly.comp (id'.prod first)
  exact listAppend' first (FenceLinks.chosen_poly.comp rest)

private theorem orient_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Nat => orient p.1 p.2) encTrial encCNF := by
  let enc := encPair encNames encNames
  let lists := fst enc encNat
  let name := snd enc encNat
  have reading : ComputableInPolyTime (fun p : (List Nat × List Nat) × Nat =>
      p.1.1.contains p.2 || p.1.2.contains p.2) (encPair enc encNat) encBool :=
    bool_or.comp ((UniformAutarky.member_poly.comp (lists.fst'.prod name)).prod
      (UniformAutarky.member_poly.comp (lists.snd'.prod name)))
  have f := fst encCNF encNames
  have evidence := (GuardAlignment.positiveNames_poly.comp SignedIncidence.crossRows_poly).comp f
  exact (PolarityChange.formula_poly
    (mask := fun (p : List Nat × List Nat) v => p.1.contains v || p.2.contains v) reading).comp
      ((evidence.prod (snd encCNF encNames)).prod f)

theorem step_poly : ComputableInPolyTime step encCNF encCNF := by
  have trials := flatMapWithInput (f := trial) GuardAlignment.choices_poly
    (certifiedPair_poly.comp orient_poly)
  exact UniformAutarky.erase_poly.comp (id'.prod (listAppend' certifiedPair_poly trials))

theorem step_size (f : CNF Nat) : (encCNF (step f)).length ≤ (encCNF f).length :=
  length_encList_sublist BatchBinary.encRow (step_sublist f)

def tryBoth (f : CNF Nat) : Option Bool :=
  if BinaryLookahead.widthTest f then AutarkyProfile.tryUnique (step f) else some false

theorem tryBoth_poly : ComputableInPolyTime tryBoth encCNF (encOption encBool) := by
  have width : ComputableInPolyTime BinaryLookahead.widthTest encCNF encBool := by
    unfold BinaryLookahead.widthTest
    fun_prop
  exact width.ite (AutarkyProfile.tryUnique_poly.comp step_poly) (const (some false))

private theorem width_iff (f : CNF Nat) :
    BinaryLookahead.widthTest f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [BinaryLookahead.widthTest,List.all_eq_true]

theorem tryBoth_sound {f : CNF Nat} {b : Bool} (found : tryBoth f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold tryBoth at found
  split at found
  · exact (AutarkyProfile.tryUnique_sound found).trans (step_threeSAT f ((width_iff f).mp (by assumption)))
  · have bad : ¬ (∀ r ∈ f, r.length ≤ 3) := fun h => (by assumption : ¬BinaryLookahead.widthTest f = true)
      ((width_iff f).mpr h)
    have b0 : false = b := Option.some.inj found
    simp [← b0,ThreeSAT,bad]

def decideWithBoth (k cap : Nat) (f : CNF Nat) : Bool :=
  if BinaryLookahead.widthTest f then AutarkyProfile.decideWithProfiles k cap (step f).dedup else false

theorem decideWithBoth_correct (k cap : Nat) (f : CNF Nat) :
    decideWithBoth k cap f = true ↔ f ∈ ThreeSAT := by
  unfold decideWithBoth
  split
  · exact (AutarkyProfile.decideWithProfiles_correct ..).trans
      ((AutarkyProfile.dedup_threeSAT _).trans (step_threeSAT f ((width_iff f).mp (by assumption))))
  · have bad : ¬ (∀ r ∈ f, r.length ≤ 3) := fun h => (by assumption : ¬BinaryLookahead.widthTest f = true)
      ((width_iff f).mpr h)
    simp [ThreeSAT,bad]

attribute [local irreducible] image

theorem range_npHard :
    NPHard encCNF {g | (∃ f, g = step (image (BinaryLookahead.reduce f))) ∧ g ∈ ThreeSAT} :=
  GuardDiscovery.hard_of_recovery step image step_poly image_poly step_sat image_sat step_sublist
    (fun _ => image_shape)

theorem reduced_outputs_from_source (f : CNF Nat) (flip : Nat → Bool) {r : Clause Nat}
    (hr : r ∈ step (PolarityChange.formula flip (image (BinaryLookahead.reduce f)))) :
    ∃ q ∈ FenceLinks.sourceRows 8 (BinaryLookahead.reduce f),
      r.Perm (PolarityChange.row flip (FenceLinks.presentedRow (tag 0) AutarkyProfile.parityMask q)) := by
  have first : 0 ∈ (BinaryLookahead.reduce f).vars :=
    CNF.mem_vars.mpr ⟨[(0,true),(1,true),(2,true)], List.mem_cons_self, true, List.mem_cons_self⟩
  have next : 1 ∈ (BinaryLookahead.reduce f).vars :=
    CNF.mem_vars.mpr ⟨[(0,true),(1,true),(2,true)], List.mem_cons_self, true,
      List.mem_cons_of_mem _ List.mem_cons_self⟩
  exact step_recovers_source (BinaryLookahead.reduceShape f) ⟨0,first,1,next,by decide⟩ flip hr

end CanonicalResidual.TwoLayerRecovery

#print axioms CanonicalResidual.TwoLayerRecovery.step_poly
#print axioms CanonicalResidual.TwoLayerRecovery.step_size
#print axioms CanonicalResidual.TwoLayerRecovery.tryBoth_poly
#print axioms CanonicalResidual.TwoLayerRecovery.tryBoth_sound
#print axioms CanonicalResidual.TwoLayerRecovery.decideWithBoth_correct
#print axioms CanonicalResidual.TwoLayerRecovery.range_npHard
#print axioms CanonicalResidual.TwoLayerRecovery.reduced_outputs_from_source
