import ModThreePairMasksRelativeSweepNative
import ResidualScopeGuardStarTriangleFreePacketBucketSweep

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet.Relative

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks
open ModThreeDense

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

set_option maxHeartbeats 1750000
attribute [local irreducible] ComputableInPolyTime

def vote (f : CNF Nat) : Option Bool :=
  if PositiveOneInExactThreeSAT.syntaxCheck f then PairMasks.Bucket.Relative.solve (board f) else none

theorem vote_exact {f : CNF Nat} {b : Bool} (hit : vote f = some b) :
    b = true ↔ f.OneSatisfiable := by
  unfold vote at hit
  split at hit
  · rename_i passed
    obtain ⟨shape,positive⟩ := (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mp passed
    exact (PairMasks.Bucket.Relative.solve_exact hit).trans (board_exact shape positive)
  · simp at hit

theorem vote_retains {f : CNF Nat} {b : Bool} (old : Sweep.vote f = some b) :
    vote f = some b := by
  by_cases ready : PositiveOneInExactThreeSAT.syntaxCheck f = true
  · have win : PairMasks.Bucket.Sweep.solve (board f) = some b := by simpa [Sweep.vote,ready] using old
    simpa [vote,ready] using PairMasks.Bucket.Relative.solve_retains win
  · simp [Sweep.vote,ready] at old

theorem vote_poly : ComputableInPolyTime vote C O :=
  PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck.ite
    (PairMasks.Bucket.Relative.solve_poly.comp board_poly) (const none)

def tryRelative (g : Padding.Gadget) (f : CNF Nat) : Option Bool := (recover g f).elim none vote

theorem tryRelative_exact {g : Padding.Gadget} {f : CNF Nat} {b : Bool}
    (hit : tryRelative g f = some b) : b = true ↔ f.Satisfiable := by
  cases found : recover g f with
  | none => simp [tryRelative,found] at hit
  | some out =>
    have yes : vote out = some b := by simpa [tryRelative,found] using hit
    exact (vote_exact yes).trans (recover_exact found)

theorem tryRelative_retains {g : Padding.Gadget} {f : CNF Nat} {b : Bool}
    (old : Sweep.trySweep g f = some b) : tryRelative g f = some b := by
  cases found : recover g f with
  | none => simp [Sweep.trySweep,found] at old
  | some out =>
    have yes : Sweep.vote out = some b := by simpa [Sweep.trySweep,found] using old
    simpa [tryRelative,found] using vote_retains yes

theorem tryRelative_poly (g : Padding.Gadget) : ComputableInPolyTime (tryRelative g) C O :=
  optionElimWithInput (body := fun (_ : CNF Nat) out => vote out)
    (recover_poly g) (const none) (vote_poly.comp (snd C C))

def decide (g : Padding.Gadget) (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (tryRelative g f).orElse (fun _ => Raw.decide g k cap f)

theorem decide_exact {g : Padding.Gadget} {k cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : decide g k cap f = some b) : b = true ↔ f.Satisfiable := by
  cases current : tryRelative g f with
  | none => exact Raw.decide_exact (by simpa [decide,current] using hit)
  | some a =>
    have eq : a = b := by simpa [decide,current] using hit
    subst a
    exact tryRelative_exact current

theorem decide_retains {g : Padding.Gadget} {k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Sweep.decide g k cap f = some b) : decide g k cap f = some b := by
  cases current : tryRelative g f with
  | some a =>
    have eq := Bool.eq_iff_iff.mpr ((tryRelative_exact current).trans (Sweep.decide_exact old).symm)
    simp [decide,current,eq]
  | none =>
    have miss : Sweep.trySweep g f = none := by
      cases known : Sweep.trySweep g f with
      | none => rfl
      | some v =>
        have same := tryRelative_retains known
        simp [current] at same
    simpa [decide,current,Sweep.decide,miss] using old

theorem decide_poly (g : Padding.Gadget) (k cap : Nat) : ComputableInPolyTime (decide g k cap) C O := by
  have route := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (tryRelative_poly g) (Raw.decide_poly g k cap) ((optionSome B).comp (snd C B))
  exact route.of_enc_eq (fun f => by cases h : tryRelative g f <;> simp [decide,h])

theorem tryRelative_on_images (g : Padding.Gadget) (f : CNF Nat) :
    tryRelative g (FeedbackPadding.pad (compactThreeSAT g f)) =
      vote (toPositiveOneInExactThreeSATThree f) := by
  simp [tryRelative,recover_on_images]

theorem tryRelative_on_padded_pack (g : Padding.Gadget) {f : CNF Nat}
    (shape : f.IsExactThreeDistinct) (positive : ∀ r ∈ f,positiveRow r = true) :
    tryRelative g (FeedbackPadding.pad (compress g (pack f))) = vote f := by
  simp [tryRelative,Pairs.recover_padded_pack g shape positive]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet.Relative
