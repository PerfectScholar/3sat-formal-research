import ResidualProbeSharedSeedPairDoubleCoverSurplusClosure
import ResidualProbeSharedSeedPairCoverComponentBandBankClosure
import ResidualProbeSharedSeedPairSaturationCloneHardNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Function
open Leaves.Closure.Joint

theorem clones_scale_margin {g : Edges} {s : Nat} (margin : SurplusAtLeast g s) :
    SurplusAtLeast (SaturationClones.blow g) (7*s) := by
  intro i h live iIn _ apart links
  obtain ⟨nonempty,source,target,separate,normal⟩ := SaturationClones.project_neighborhood live iIn apart links
  have lower := margin nonempty source target separate normal
  have a := SaturationClones.support_bound iIn
  have b := SaturationClones.full_bound g h
  omega

theorem close_eq_at_margin_two {g : Edges} (stable : SurplusAtLeast g 2) : close g = (g,0) := by
  have stopped := (reduce_none_iff_margin_two g).mpr stable
  have initial : Neighborhood.step reduce ((g,0),false) = ((g,0),true) :=
    by simp [Neighborhood.step,stopped]
  have frozen : Neighborhood.step reduce ((g,0),true) = ((g,0),true) := rfl
  unfold close Neighborhood.run
  rw [iterate_succ_apply,initial,iterate_fixed frozen]

theorem hard_instances_margin_seven (q : VertexCoverInstance) :
    SurplusAtLeast (SaturationClones.reduce q).1 7 := by
  have stopped := Tie.FixedPoint.reduce_fixed q
  have fixed :=
    FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition.no_pin_at_global_fixed_point stopped
  exact clones_scale_margin (surplus_one_of_fixed fixed)

theorem hard_instances_survive_closure (q : VertexCoverInstance) :
    close (SaturationClones.reduce q).1 = ((SaturationClones.reduce q).1,0) := by
  apply close_eq_at_margin_two
  intro i h live iIn hIn apart links
  have seven := hard_instances_margin_seven q live iIn hIn apart links
  omega

def MarginTwoCover : Set Tie.FixedPoint.Query := {q | SurplusAtLeast q.1 2 ∧ Tie.FixedPoint.within q}

theorem vertex_cover_to_margin_two : PolyTimeReducible encVertexCoverInstance
    Tie.FixedPoint.encQuery VertexCover MarginTwoCover := by
  refine ⟨SaturationClones.reduce,SaturationClones.reduce_poly,fun q => ?_⟩
  have two : SurplusAtLeast (SaturationClones.reduce q).1 2 := by
    intro i h live iIn hIn apart links
    have seven := hard_instances_margin_seven q live iIn hIn apart links
    omega
  exact (SaturationClones.reduce_exact q).symm.trans
    ⟨fun yes => ⟨two,yes⟩,And.right⟩

theorem margin_two_cover_npHard : NPHard Tie.FixedPoint.encQuery MarginTwoCover :=
  VertexCover_npComplete.2.trans vertex_cover_to_margin_two

def amplifyRounds (r : Nat) (q : Tie.FixedPoint.Query) : Tie.FixedPoint.Query :=
  (SaturationClones.amplify^[r]) q

theorem amplified_margin (r : Nat) (q : Tie.FixedPoint.Query) (start : SurplusAtLeast q.1 1) :
    SurplusAtLeast (amplifyRounds r q).1 (7^r) := by
  induction r with
  | zero => exact start
  | succ r previous =>
    have stronger := clones_scale_margin previous
    change SurplusAtLeast ((SaturationClones.amplify^[r+1]) q).1 (7^(r+1))
    rw [iterate_succ_apply',Nat.pow_succ,Nat.mul_comm (7^r) 7]
    exact stronger

theorem amplify_rounds_exact (r : Nat) (q : Tie.FixedPoint.Query) :
    Tie.FixedPoint.within (amplifyRounds r q) ↔ Tie.FixedPoint.within q := by
  induction r generalizing q with
  | zero => rfl
  | succ r ih =>
    change Tie.FixedPoint.within ((SaturationClones.amplify^[r+1]) q) ↔ _
    rw [iterate_succ_apply]
    exact (ih (SaturationClones.amplify q)).trans (SaturationClones.blow_budget _ _)

theorem amplify_rounds_poly (r : Nat) : ComputableInPolyTime (amplifyRounds r)
    Tie.FixedPoint.encQuery Tie.FixedPoint.encQuery := by
  induction r with
  | zero => exact id'
  | succ r previous =>
    exact (SaturationClones.amplify_poly.comp previous).of_enc_eq (fun q => by
      rw [amplifyRounds,iterate_succ_apply']; rfl)

def MarginCover (threshold : Nat) : Set Tie.FixedPoint.Query :=
  {q | SurplusAtLeast q.1 threshold ∧ Tie.FixedPoint.within q}

theorem fixed_margin_cover_npHard (threshold : Nat) : NPHard Tie.FixedPoint.encQuery (MarginCover threshold) := by
  apply VertexCover_npComplete.2.trans
  let f := Tie.FixedPoint.reduce
  let send := amplifyRounds threshold ∘ f
  refine ⟨send,(amplify_rounds_poly threshold).comp Tie.FixedPoint.reduce_poly,fun q => ?_⟩
  change q ∈ VertexCover ↔ SurplusAtLeast (amplifyRounds threshold (f q)).1 threshold ∧
    Tie.FixedPoint.within (amplifyRounds threshold (f q))
  have base : SurplusAtLeast (f q).1 1 := surplus_one_of_fixed
    (FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition.no_pin_at_global_fixed_point
      (Tie.FixedPoint.reduce_fixed q))
  have big := amplified_margin threshold (f q) base
  have growth (r : Nat) : r ≤ 7^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have positive : 0 < 7^r := by positivity
      rw [Nat.pow_succ]
      omega
  have small : SurplusAtLeast (amplifyRounds threshold (f q)).1 threshold := by
    intro i h live iIn hIn apart links
    exact (Nat.add_le_add_left (growth threshold) i.card).trans (big live iIn hIn apart links)
  rw [(amplify_rounds_exact threshold (f q)).trans (Tie.FixedPoint.reduce_correct q)]
  exact ⟨fun yes => ⟨small,yes⟩,And.right⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
