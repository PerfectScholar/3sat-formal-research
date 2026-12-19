import ResidualNAEQuadraticSignedBalanceModFourInference
import ResidualNAEQuadraticSignedBalanceGenericFeedbackFast

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.ModFourFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Feedback (State Models OptionModels scopeNames pool)
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

/-- Use the deduplicated scope for both modular and affine queries. The
resource certificate is measured in the original scope. -/
def propose (ns : List Nat) (s : State) : Option State :=
  (ModFourInference.propagateWith ns.dedup s).bind (AffineFeedback.propose ns.dedup)

theorem pool_dedup (ns : List Nat) (p : Pin) : p∈pool ns.dedup↔p∈pool ns := by
  rw [Feedback.pool_mem,Feedback.pool_mem]
  simp only [List.mem_dedup]

theorem propose_exact (ns : List Nat) (s : State) (a : Nat→Bool) (cover : names s.2⊆ns) :
    OptionModels (propose ns s) a↔Models s a := by
  have first := ModFourInference.propagate_with_exact ns.dedup s a
  cases h : ModFourInference.propagateWith ns.dedup s with
  | none => simpa [propose,h,OptionModels] using first
  | some mid =>
    have same : mid.2=s.2 := by
      unfold ModFourInference.propagateWith at h
      split at h
      · exact (congrArg Prod.snd (Option.some.inj h)).symm
      · contradiction
    have support : names mid.2⊆ns.dedup := by
      rw [same]
      exact fun _ hx=>List.mem_dedup.mpr (cover hx)
    have second := AffineFeedback.propose_exact ns.dedup mid a support
    have firstExact : Models mid a↔Models s a := by simpa [h,OptionModels] using first
    simpa [propose,h,OptionModels] using second.trans firstExact

theorem propose_resources (ns : List Nat) (s out : State) (hit : propose ns s=some out)
    (cover : names s.2⊆ns) (base : s.1⊆pool ns) :
    out.1.Nodup ∧ out.1⊆pool ns ∧ names out.2⊆ns ∧
      positions out.2≤positions s.2 ∧ out.2.length ≤ s.2.length := by
  have base' : s.1⊆pool ns.dedup := fun _ h=>(pool_dedup _ _).mpr (base h)
  cases h : ModFourInference.propagateWith ns.dedup s with
  | none => simp [propose,h] at hit
  | some mid =>
    obtain ⟨pins,same⟩ := ModFourInference.propagate_resources ns.dedup s mid h base'
    have support : names mid.2⊆ns.dedup := by
      rw [same]
      exact fun _ hx=>List.mem_dedup.mpr (cover hx)
    obtain ⟨nd,ps,ns',pos,len⟩ := AffineFeedback.propose_resources ns.dedup mid out
      (by simpa [propose,h] using hit) support pins
    exact ⟨nd,fun _ hx=>(pool_dedup _ _).mp (ps hx),fun _ hx=>List.mem_dedup.mp (ns' hx),
      by simpa only [same] using pos,by simpa only [same] using len⟩

theorem good : GenericFeedback.Good propose := ⟨propose_exact,propose_resources⟩

def close (s : State) : Option State := GenericFeedback.fastClose propose s

theorem close_exact (s : State) (a : Nat→Bool) : OptionModels (close s) a↔Models s a :=
  GenericFeedback.fast_close_exact good s a

theorem close_fixed (s : State) :
    GenericFeedback.tick propose (scopeNames s) (close s)=close s :=
  GenericFeedback.fast_close_fixed propose s

private abbrev Ns := encList encNat
private abbrev S := Feedback.encState
private abbrev O := encOption S
private abbrev X := encPair Ns S

attribute [local irreducible] ModFourInference.propagateWith AffineFeedback.propose in
theorem propose_poly : ComputableInPolyTime (fun p : List Nat×State=>propose p.1 p.2) X O := by
  let names := (AutarkyProfile.dedup_poly encNat).comp (fst Ns S)
  let pre := ModFourInference.propagate_with_poly.comp (names.prod (snd Ns S))
  let post := AffineFeedback.propose_poly.comp ((names.comp (fst X S)).prod (snd X S))
  exact GenericFeedback.bind_poly X S S pre post

theorem close_poly : ComputableInPolyTime close S O :=
  GenericFeedback.fast_close_poly good propose_poly

#print axioms propose_exact
#print axioms propose_resources
#print axioms close_exact
#print axioms close_fixed
#print axioms close_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.ModFourFeedback

