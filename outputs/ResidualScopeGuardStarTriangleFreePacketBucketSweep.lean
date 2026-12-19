import ModThreePairMasksBucketSweepNative
import ResidualScopeGuardStarTriangleFreePacketBucket

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet.Sweep

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks
open ModThreeDense

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

set_option maxHeartbeats 1750000
attribute [local irreducible] ComputableInPolyTime

def vote (f : CNF Nat) : Option Bool :=
  if PositiveOneInExactThreeSAT.syntaxCheck f then PairMasks.Bucket.Sweep.solve (board f) else none

theorem vote_exact {f : CNF Nat} {b : Bool} (hit : vote f = some b) :
    b = true ↔ f.OneSatisfiable := by
  unfold vote at hit
  split at hit
  · rename_i passed
    obtain ⟨shape,positive⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mp passed
    exact (PairMasks.Bucket.Sweep.solve_exact hit).trans (board_exact shape positive)
  · simp at hit

theorem vote_retains {f : CNF Nat} {b : Bool} (old : Bucket.vote f = some b) :
    vote f = some b := by
  by_cases ready : PositiveOneInExactThreeSAT.syntaxCheck f = true
  · have win : PairMasks.Bucket.solve (board f) = some b := by simpa [Bucket.vote,ready] using old
    simpa [vote,ready] using PairMasks.Bucket.Sweep.solve_retains win
  · simp [Bucket.vote,ready] at old

theorem vote_poly : ComputableInPolyTime vote C O :=
  PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck.ite
    (PairMasks.Bucket.Sweep.solve_poly.comp board_poly) (const none)

def trySweep (g : Padding.Gadget) (f : CNF Nat) : Option Bool := (recover g f).elim none vote

theorem trySweep_exact {g : Padding.Gadget} {f : CNF Nat} {b : Bool}
    (hit : trySweep g f = some b) : b = true ↔ f.Satisfiable := by
  cases found : recover g f with
  | none => simp [trySweep,found] at hit
  | some out =>
    have yes : vote out = some b := by simpa [trySweep,found] using hit
    exact (vote_exact yes).trans (recover_exact found)

theorem trySweep_retains {g : Padding.Gadget} {f : CNF Nat} {b : Bool}
    (old : Bucket.tryBucket g f = some b) : trySweep g f = some b := by
  cases found : recover g f with
  | none => simp [Bucket.tryBucket,found] at old
  | some out =>
    have yes : Bucket.vote out = some b := by simpa [Bucket.tryBucket,found] using old
    simpa [trySweep,found] using vote_retains yes

theorem trySweep_poly (g : Padding.Gadget) : ComputableInPolyTime (trySweep g) C O :=
  optionElimWithInput (body := fun (_ : CNF Nat) out => vote out)
    (recover_poly g) (const none) (vote_poly.comp (snd C C))

def decide (g : Padding.Gadget) (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (trySweep g f).orElse (fun _ => Raw.decide g k cap f)

theorem decide_exact {g : Padding.Gadget} {k cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : decide g k cap f = some b) : b = true ↔ f.Satisfiable := by
  cases current : trySweep g f with
  | none => exact Raw.decide_exact (by simpa [decide,current] using hit)
  | some a =>
    have eq : a = b := by simpa [decide,current] using hit
    subst a
    exact trySweep_exact current

theorem decide_retains {g : Padding.Gadget} {k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Bucket.decide g k cap f = some b) : decide g k cap f = some b := by
  cases current : trySweep g f with
  | some a =>
    have eq := Bool.eq_iff_iff.mpr ((trySweep_exact current).trans (Bucket.decide_exact old).symm)
    simp [decide,current,eq]
  | none =>
    have miss : Bucket.tryBucket g f = none := by
      cases known : Bucket.tryBucket g f with
      | none => rfl
      | some v =>
        have same := trySweep_retains known
        simp [current] at same
    simpa [decide,current,Bucket.decide,miss] using old

theorem decide_poly (g : Padding.Gadget) (k cap : Nat) : ComputableInPolyTime (decide g k cap) C O := by
  have route := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (trySweep_poly g) (Raw.decide_poly g k cap) ((optionSome B).comp (snd C B))
  exact route.of_enc_eq (fun f => by cases h : trySweep g f <;> simp [decide,h])

theorem trySweep_on_images (g : Padding.Gadget) (f : CNF Nat) :
    trySweep g (FeedbackPadding.pad (compactThreeSAT g f)) =
      vote (toPositiveOneInExactThreeSATThree f) := by
  simp [trySweep,recover_on_images]

theorem trySweep_on_padded_pack (g : Padding.Gadget) {f : CNF Nat}
    (shape : f.IsExactThreeDistinct) (positive : ∀ r ∈ f,positiveRow r = true) :
    trySweep g (FeedbackPadding.pad (compress g (pack f))) = vote f := by
  simp [trySweep,Pairs.recover_padded_pack g shape positive]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet.Sweep
