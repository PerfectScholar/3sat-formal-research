import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointPairSearch
import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyShadowNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.CombinedJoint

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
open TallyBank (ValidState)
open TallyBank.Closure (rank)
open TallyAffine (allNames)
open Combined (totalRank DomainBound)
set_option maxHeartbeats 1600000

def step (cap : Nat) (s : TallyState) : TallyState :=
  let old := Combined.step cap s
  if rank old.2<rank s.2 then old else (JointPair.Search.choose cap s).getD s

theorem step_cases (cap : Nat) (s : TallyState) :
    step cap s=Combined.step cap s ∨ JointPair.Search.choose cap s=some (step cap s) ∨ step cap s=s := by
  unfold step
  dsimp only
  split
  · exact Or.inl rfl
  · cases h : JointPair.Search.choose cap s with
    | none => exact Or.inr (Or.inr rfl)
    | some t => exact Or.inr (Or.inl rfl)

theorem step_exact (cap : Nat) (s : TallyState) (valid : ValidState cap s) :
    (∃ a,Direction.Models (step cap s) a)↔∃ a,Direction.Models s a := by
  rcases step_cases cap s with h|h|h
  · rw [h]; exact Combined.step_exact cap s valid
  · exact JointPair.Search.choose_exact cap s _ valid h
  · rw [h]

theorem step_valid (cap : Nat) (s : TallyState) (valid : ValidState cap s) : ValidState cap (step cap s) := by
  rcases step_cases cap s with h|h|h
  · rw [h]; exact Combined.step_valid cap s valid
  · exact (JointPair.Search.choose_resource cap s _ valid h).1
  · rwa [h]

theorem step_progress (cap : Nat) (s : TallyState) (changed : step cap s≠s) : rank (step cap s).2<rank s.2 := by
  rcases step_cases cap s with old|new|same
  · rw [old] at changed ⊢
    exact Combined.step_progress cap s changed
  · exact JointPair.Search.choose_decreases cap s _ new
  · exact (changed same).elim

theorem step_rank (cap : Nat) (s : TallyState) : rank (step cap s).2≤rank s.2 := by
  by_cases fixed : step cap s=s
  · rw [fixed]
  · exact (step_progress cap s fixed).le

theorem step_total (cap : Nat) (s : TallyState) (valid : ValidState cap s) : totalRank (step cap s)≤totalRank s := by
  rcases step_cases cap s with old|new|same
  · rw [old]; exact Combined.step_total cap s
  · have linear := (JointPair.Search.choose_resource cap s _ valid new).2.2.1
    have smaller := JointPair.Search.choose_decreases cap s _ new
    unfold totalRank
    rw [linear]
    omega
  · rw [same]

theorem step_scope (cap : Nat) (s : TallyState) (valid : ValidState cap s) : allNames (step cap s)⊆allNames s := by
  rcases step_cases cap s with old|new|same
  · rw [old]; exact Combined.step_scope cap s
  · obtain ⟨_,scope,linear,_⟩ := JointPair.Search.choose_resource cap s _ valid new
    intro x xm
    rcases List.mem_append.mp xm with affine|nonlinear
    · rw [linear] at affine
      exact List.mem_append_left _ affine
    · exact List.mem_append_right _ (scope nonlinear)
  · rw [same]

theorem step_domain (cap : Nat) (s : TallyState) (valid : ValidState cap s) (r : TallyRow)
    (rm : r∈(step cap s).2) : r∈s.2 ∨ DomainBound cap r := by
  rcases step_cases cap s with old|new|same
  · rw [old] at rm
    exact Combined.step_domain cap s valid r rm
  · exact (JointPair.Search.choose_resource cap s _ valid new).2.2.2 r rm
  · rw [same] at rm; exact Or.inl rm

theorem fixed_after (cap n : Nat) (s : TallyState) (room : rank s.2<n) :
    step cap ((step cap)^[n] s)=(step cap)^[n] s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases fixed : step cap s=s
    · rw [Function.iterate_fixed fixed]; exact fixed
    · have drop := step_progress cap s fixed
      rw [Function.iterate_succ_apply]
      exact ih (step cap s) (by omega)

theorem iterate_valid (cap n : Nat) (s : TallyState) (valid : ValidState cap s) : ValidState cap ((step cap)^[n] s) := by
  induction n with
  | zero => exact valid
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_valid _ _ ih

theorem iterate_exact (cap n : Nat) (s : TallyState) (valid : ValidState cap s) :
    (∃ a,Direction.Models ((step cap)^[n] s) a)↔∃ a,Direction.Models s a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_exact _ _ (iterate_valid cap n s valid)).trans ih

theorem iterate_invariants (cap n : Nat) (s : TallyState) (valid : ValidState cap s) :
    let out := (step cap)^[n] s
    allNames out⊆allNames s ∧ totalRank out≤totalRank s ∧
      (∀ r∈out.2,r∈s.2 ∨ DomainBound cap r) := by
  induction n with
  | zero => exact ⟨fun _ h=>h,le_rfl,fun _ rm=>Or.inl rm⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    let p := (step cap)^[n] s
    have vp := iterate_valid cap n s valid
    obtain ⟨scope,total,domain⟩ := ih
    refine ⟨fun _ h=>scope (step_scope cap p vp h),(step_total cap p vp).trans total,?_⟩
    intro r rm
    rcases step_domain cap p vp r rm with old|new
    · exact domain r old
    · exact Or.inr new

def close (cap : Nat) (s : TallyState) : TallyState := (step cap)^[rank s.2+1] s

theorem close_fixed (cap : Nat) (s : TallyState) : step cap (close cap s)=close cap s := fixed_after cap _ s (by omega)

theorem close_exact (cap : Nat) (s : TallyState) (valid : ValidState cap s) :
    (∃ a,Direction.Models (close cap s) a)↔∃ a,Direction.Models s a := iterate_exact cap _ s valid

theorem fixed_excludes (cap : Nat) (s : TallyState) (fixed : step cap s=s) :
    Combined.step cap s=s ∧ JointPair.Search.choose cap s=none := by
  have noOld : ¬rank (Combined.step cap s).2<rank s.2 := by
    intro smaller
    have eq : step cap s=Combined.step cap s := by simp [step,smaller]
    rw [←eq,fixed] at smaller
    exact (Nat.lt_irrefl _ smaller)
  refine ⟨?_,?_⟩
  · by_contra changed
    exact noOld (Combined.step_progress cap s changed)
  · cases h : JointPair.Search.choose cap s with
    | none => rfl
    | some out =>
      have eq : step cap s=out := by simp [step,noOld,h]
      have smaller := JointPair.Search.choose_decreases cap s out h
      rw [←eq,fixed] at smaller
      exact (Nat.lt_irrefl _ smaller).elim

#print axioms step_exact
#print axioms iterate_invariants
#print axioms close_exact
#print axioms fixed_excludes

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.CombinedJoint
