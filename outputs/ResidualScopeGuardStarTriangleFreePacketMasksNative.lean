import ResidualScopeGuardStarTriangleFreePacketMasks
import ModThreeCoordinateMasksNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks

private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B
private abbrev T := encPair N (encPair N N)

set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

private theorem triple_poly : ComputableInPolyTime Periods.Barrier.triple R T := by
  have field (i : Nat) : ComputableInPolyTime (fun r : Clause Nat => (r.getD i (0,false)).1) R N :=
    (EUThreeSAT.computableInPolyTime_literalAt i).fst'
  exact (field 0).prod ((field 1).prod (field 2))

theorem board_poly : ComputableInPolyTime board C ModThreeDense.encInput :=
  Periods.Counting.compile_poly.comp (map triple_poly)

theorem vote_poly : ComputableInPolyTime vote C O :=
  PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck.ite
    (ModThreeDense.CoordinateMasks.solve_poly.comp board_poly) (const none)

theorem tryMasks_poly (g : Padding.Gadget) : ComputableInPolyTime (tryMasks g) C O :=
  optionElimWithInput (body := fun (_ : CNF Nat) out => vote out)
    (recover_poly g) (const none) (vote_poly.comp (snd C C))

theorem decide_poly (g : Padding.Gadget) (k cap : Nat) : ComputableInPolyTime (decide g k cap) C O := by
  have found := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (tryMasks_poly g) (Raw.decide_poly g k cap) ((optionSome B).comp (snd C B))
  exact found.of_enc_eq (fun f => by cases h : tryMasks g f <;> simp [decide,h])

theorem decide_retains {g : Padding.Gadget} {k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Raw.decide g k cap f = some b) : decide g k cap f = some b := by
  cases h : tryMasks g f with
  | none => simp [decide,h,old]
  | some a =>
    have eq := Bool.eq_iff_iff.mpr ((tryMasks_exact h).trans (Raw.decide_exact old).symm)
    simp [decide,h,eq]

theorem tryMasks_on_padded_pack (g : Padding.Gadget) {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (positive : ∀ r ∈ f,positiveRow r = true) :
    tryMasks g (FeedbackPadding.pad (compress g (pack f))) = vote f := by
  have packed : (pack f).IsExactThreeDistinct := by
    intro r hr
    obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp hr
    exact EUThreeSAT.exact_clause _ (shape _ hc) r h
  have ready := FeedbackPadding.recognizes_pad (compress_shape (g := g) packed)
  have peel : Raw.input (FeedbackPadding.pad (compress g (pack f))) = compress g (pack f) := by
    rw [Raw.input,ite_eq_left ready,FeedbackPadding.decode_pad]
  have parsed : recover g (FeedbackPadding.pad (compress g (pack f))) = some f := by
    rw [recover,peel]
    change (Raw.extract g (SharedPads.encode g (colour (pack f)) (pack f))).bind read = some f
    rw [Raw.extract_encode]
    simp [read,unwire_bare packed,decode_pack shape positive]
  simp [tryMasks,parsed]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet

