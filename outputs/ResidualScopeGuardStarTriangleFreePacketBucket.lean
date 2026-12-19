import ModThreePairMasksBucketNative
import ResidualScopeGuardStarTriangleFreePacketPeel

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet.Bucket

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks
open ModThreeDense

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

set_option maxHeartbeats 1750000
attribute [local irreducible] ComputableInPolyTime

def vote (f : CNF Nat) : Option Bool :=
  if PositiveOneInExactThreeSAT.syntaxCheck f then PairMasks.Bucket.solve (board f) else none

theorem vote_exact {f : CNF Nat} {b : Bool} (hit : vote f = some b) :
    b = true ↔ f.OneSatisfiable := by
  unfold vote at hit
  split at hit
  · rename_i passed
    obtain ⟨shape,positive⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mp passed
    exact (PairMasks.Bucket.solve_exact hit).trans (board_exact shape positive)
  · simp at hit

theorem vote_retains {f : CNF Nat} {b : Bool} (old : Peel.vote f = some b) :
    vote f = some b := by
  by_cases ready : PositiveOneInExactThreeSAT.syntaxCheck f = true
  · have win : PairMasks.Peel.solve (board f) = some b := by simpa [Peel.vote,ready] using old
    simpa [vote,ready] using PairMasks.Bucket.solve_retains win
  · simp [Peel.vote,ready] at old

theorem vote_poly : ComputableInPolyTime vote C O :=
  PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck.ite
    (PairMasks.Bucket.solve_poly.comp board_poly) (const none)

def tryBucket (g : Padding.Gadget) (f : CNF Nat) : Option Bool := (recover g f).elim none vote

theorem tryBucket_exact {g : Padding.Gadget} {f : CNF Nat} {b : Bool}
    (hit : tryBucket g f = some b) : b = true ↔ f.Satisfiable := by
  cases found : recover g f with
  | none => simp [tryBucket,found] at hit
  | some out =>
    have yes : vote out = some b := by simpa [tryBucket,found] using hit
    exact (vote_exact yes).trans (recover_exact found)

theorem tryBucket_retains {g : Padding.Gadget} {f : CNF Nat} {b : Bool}
    (old : Peel.tryPeel g f = some b) : tryBucket g f = some b := by
  cases found : recover g f with
  | none => simp [Peel.tryPeel,found] at old
  | some out =>
    have yes : Peel.vote out = some b := by simpa [Peel.tryPeel,found] using old
    simpa [tryBucket,found] using vote_retains yes

theorem tryBucket_poly (g : Padding.Gadget) : ComputableInPolyTime (tryBucket g) C O :=
  optionElimWithInput (body := fun (_ : CNF Nat) out => vote out)
    (recover_poly g) (const none) (vote_poly.comp (snd C C))

def decide (g : Padding.Gadget) (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (tryBucket g f).orElse (fun _ => Raw.decide g k cap f)

theorem decide_exact {g : Padding.Gadget} {k cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : decide g k cap f = some b) : b = true ↔ f.Satisfiable := by
  cases current : tryBucket g f with
  | none => exact Raw.decide_exact (by simpa [decide,current] using hit)
  | some a =>
    have eq : a = b := by simpa [decide,current] using hit
    subst a
    exact tryBucket_exact current

theorem decide_retains {g : Padding.Gadget} {k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Peel.decide g k cap f = some b) : decide g k cap f = some b := by
  cases current : tryBucket g f with
  | some a =>
    have eq := Bool.eq_iff_iff.mpr ((tryBucket_exact current).trans (Peel.decide_exact old).symm)
    simp [decide,current,eq]
  | none =>
    have miss : Peel.tryPeel g f = none := by
      cases known : Peel.tryPeel g f with
      | none => rfl
      | some v =>
        have same := tryBucket_retains known
        simp [current] at same
    simpa [decide,current,Peel.decide,miss] using old

theorem decide_poly (g : Padding.Gadget) (k cap : Nat) : ComputableInPolyTime (decide g k cap) C O := by
  have route := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (tryBucket_poly g) (Raw.decide_poly g k cap) ((optionSome B).comp (snd C B))
  exact route.of_enc_eq (fun f => by cases h : tryBucket g f <;> simp [decide,h])

theorem tryBucket_on_images (g : Padding.Gadget) (f : CNF Nat) :
    tryBucket g (FeedbackPadding.pad (compactThreeSAT g f)) =
      vote (toPositiveOneInExactThreeSATThree f) := by
  simp [tryBucket,recover_on_images]

theorem tryBucket_on_padded_pack (g : Padding.Gadget) {f : CNF Nat}
    (shape : f.IsExactThreeDistinct) (positive : ∀ r ∈ f,positiveRow r = true) :
    tryBucket g (FeedbackPadding.pad (compress g (pack f))) = vote f := by
  simp [tryBucket,Pairs.recover_padded_pack g shape positive]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet.Bucket
