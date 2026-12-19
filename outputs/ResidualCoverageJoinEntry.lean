import ResidualCoverageJoinRepair
import ResidualCoverageJoinNative

/-! The connected skip also survives the ordinary entry-point cleanup. -/
namespace CanonicalResidual.CoverageJoin

open Cslib Cslib.Complexity Cslib.Logic.PL Finset GridBarrier

theorem normalized_seven (f : CNF Nat) :
    7 ≤ (vars (encode (SupportBlindReduction.reduceThreeSAT f))).card := by
  have original (q : CNF Nat) : 7 ≤ (vars (encode (SupportBlindReduction.native q))).card := by
    have shape := SupportBlindReduction.native_shape q
    rw [vars_encode_no_taut _ (fun c hc => (source_row (shape.1 c hc).1 (shape.1 c hc).2).2)]
    let pins := DistinctSupportPins.pins.relabel Fin.val
    have seven : 7 ≤ (pins.vars.toFinset).card := by decide
    apply seven.trans (Finset.card_le_card ?_)
    intro v present
    obtain ⟨r,hr,s,lit⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp present)
    exact List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨r,List.mem_append_right _ hr,s,lit⟩)
  unfold SupportBlindReduction.reduceThreeSAT
  split <;> exact original _

theorem native_preprocess (f : CNF Nat) : encode (Obligation.preprocess (native f)) = encode (native f) := by
  let clean := Obligation.cleanRows (native f)
  let seed := encode (SupportBlindReduction.reduceThreeSAT f)
  have names : 7 ≤ (Obligation.sourceRoots seed).card :=
    (normalized_seven f).trans (Obligation.sourceRoots_count seed)
  have shape : Obligation.keyOf clean = joined (SplitSigns.split seed) :=
    (Obligation.key_cleanRows _).trans (native_encode f)
  have inert := joined_log_fixed seed clean shape names
  unfold Obligation.preprocess
  change encode (Obligation.reduce (Obligation.logCap clean) (vars (Obligation.keyOf clean)).card clean) = _
  cases sz : (vars (Obligation.keyOf clean)).card <;>
    simpa only [Obligation.reduce,inert] using SplitSigns.encode_clean (native f)

def PreparedConnectedSkip (f : CNF Nat) : Prop :=
  ConnectedSkip f ∧ encode (Obligation.preprocess f) = encode f

theorem preparedConnectedSkip_npHard : NPHard encCNF {f | PreparedConnectedSkip f ∧ f.Satisfiable} :=
  ThreeSAT_npHard.trans ⟨native,native_poly,fun f =>
    ⟨fun yes => ⟨⟨native_skip f,native_preprocess f⟩,(native_sat f).mpr yes⟩,
      fun yes => (native_sat f).mp yes.2⟩⟩

end CanonicalResidual.CoverageJoin

#print axioms CanonicalResidual.CoverageJoin.preparedConnectedSkip_npHard
