import ModThreePairMasksNative
import ResidualScopeGuardStarTriangleFreePacketMasksNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet.Pairs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks
open ModThreeDense

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

set_option maxHeartbeats 1700000
attribute [local irreducible] ComputableInPolyTime

def vote (f : CNF Nat) : Option Bool :=
  if PositiveOneInExactThreeSAT.syntaxCheck f then PairMasks.solve (board f) else none

theorem vote_exact {f : CNF Nat} {b : Bool} (hit : vote f = some b) :
    b = true ↔ f.OneSatisfiable := by
  unfold vote at hit
  split at hit
  · rename_i passed
    obtain ⟨shape,positive⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mp passed
    exact (PairMasks.solve_exact hit).trans (board_exact shape positive)
  · simp at hit

theorem vote_retains {f : CNF Nat} {b : Bool} (old : Packet.vote f = some b) :
    vote f = some b := by
  by_cases ready : PositiveOneInExactThreeSAT.syntaxCheck f = true
  · have won : ModThreeDense.CoordinateMasks.solve (board f) = some b := by
      simpa [Packet.vote,ready] using old
    simpa [vote,ready] using PairMasks.solve_retains won
  · simp [Packet.vote,ready] at old

theorem vote_poly : ComputableInPolyTime vote C O :=
  PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck.ite
    (PairMasks.solve_poly.comp board_poly) (const none)

def tryPairs (g : Padding.Gadget) (f : CNF Nat) : Option Bool := (recover g f).elim none vote

theorem tryPairs_exact {g : Padding.Gadget} {f : CNF Nat} {b : Bool} (hit : tryPairs g f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : recover g f with
  | none => simp [tryPairs,found] at hit
  | some out =>
    have yes : vote out = some b := by simpa [tryPairs,found] using hit
    exact (vote_exact yes).trans (recover_exact found)

theorem tryPairs_retains {g : Padding.Gadget} {f : CNF Nat} {b : Bool} (old : tryMasks g f = some b) :
    tryPairs g f = some b := by
  cases found : recover g f with
  | none => simp [tryMasks,found] at old
  | some out =>
    have yes : Packet.vote out = some b := by simpa [tryMasks,found] using old
    simpa [tryPairs,found] using vote_retains yes

theorem tryPairs_poly (g : Padding.Gadget) : ComputableInPolyTime (tryPairs g) C O :=
  optionElimWithInput (body := fun (_ : CNF Nat) out => vote out)
    (recover_poly g) (const none) (vote_poly.comp (snd C C))

/-- Pair masks subsume the unary pass, so a missed pair verdict goes directly
to the previously verified raw route. -/
def decide (g : Padding.Gadget) (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (tryPairs g f).orElse (fun _ => Raw.decide g k cap f)

theorem decide_exact {g : Padding.Gadget} {k cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : decide g k cap f = some b) : b = true ↔ f.Satisfiable := by
  cases current : tryPairs g f with
  | none => exact Raw.decide_exact (by simpa [decide,current] using hit)
  | some a =>
    have eq : a = b := by simpa [decide,current] using hit
    subst a
    exact tryPairs_exact current

theorem decide_retains {g : Padding.Gadget} {k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Packet.decide g k cap f = some b) : decide g k cap f = some b := by
  cases current : tryPairs g f with
  | some a =>
    have eq := Bool.eq_iff_iff.mpr ((tryPairs_exact current).trans (Packet.decide_exact old).symm)
    simp [decide,current,eq]
  | none =>
    have miss : tryMasks g f = none := by
      cases known : tryMasks g f with
      | none => rfl
      | some v =>
        have same := tryPairs_retains known
        simp [current] at same
    simpa [decide,current,Packet.decide,miss] using old

theorem decide_poly (g : Padding.Gadget) (k cap : Nat) : ComputableInPolyTime (decide g k cap) C O := by
  have route := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (tryPairs_poly g) (Raw.decide_poly g k cap) ((optionSome B).comp (snd C B))
  exact route.of_enc_eq (fun f => by cases h : tryPairs g f <;> simp [decide,h])

theorem tryPairs_on_images (g : Padding.Gadget) (f : CNF Nat) :
    tryPairs g (FeedbackPadding.pad (compactThreeSAT g f)) =
      vote (toPositiveOneInExactThreeSATThree f) := by
  simp [tryPairs,recover_on_images]

theorem recover_padded_pack (g : Padding.Gadget) {f : CNF Nat}
    (shape : f.IsExactThreeDistinct) (positive : ∀ r ∈ f,positiveRow r = true) :
    recover g (FeedbackPadding.pad (compress g (pack f))) = some f := by
  have packed : (pack f).IsExactThreeDistinct := by
    intro r hr
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp hr
    exact EUThreeSAT.exact_clause _ (shape _ hs) r h
  have ready := FeedbackPadding.recognizes_pad (compress_shape (g := g) packed)
  have peel : Raw.input (FeedbackPadding.pad (compress g (pack f))) = compress g (pack f) := by
    rw [Raw.input,ite_eq_left ready,FeedbackPadding.decode_pad]
  rw [recover,peel]
  change (Raw.extract g (SharedPads.encode g (colour (pack f)) (pack f))).bind read = some f
  rw [Raw.extract_encode]
  simp [read,unwire_bare packed,decode_pack shape positive]

theorem tryPairs_on_padded_pack (g : Padding.Gadget) {f : CNF Nat}
    (shape : f.IsExactThreeDistinct) (positive : ∀ r ∈ f,positiveRow r = true) :
    tryPairs g (FeedbackPadding.pad (compress g (pack f))) = vote f := by
  simp [tryPairs,recover_padded_pack g shape positive]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet.Pairs

