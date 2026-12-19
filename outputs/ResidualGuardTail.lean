import ResidualGuardDiscoveryNative
import ResidualGuardRecovery
import ResidualUniqueAutarkyNative

/-! Input-width correctness and the cost boundary of the extracted residual. -/
namespace CanonicalResidual.GuardDiscovery

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def decideWithGuard (k cap : Nat) (f : CNF Nat) : Bool :=
  if BinaryLookahead.widthTest f then AutarkyProfile.decideWithProfiles k cap (step f).dedup else false

theorem decideWithGuard_correct (k cap : Nat) (f : CNF Nat) :
    decideWithGuard k cap f = true ↔ f ∈ ThreeSAT := by
  have width : BinaryLookahead.widthTest f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
    simp [BinaryLookahead.widthTest,List.all_eq_true]
  unfold decideWithGuard
  split
  · have wf := width.mp (by assumption)
    have ws : ∀ r ∈ step f, r.length ≤ 3 := fun r hr => wf r ((step_sublist f).subset hr)
    have same : step f ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
      (and_iff_right ws).trans ((step_sat f).trans (and_iff_right wf).symm)
    exact (AutarkyProfile.decideWithProfiles_correct ..).trans
      ((AutarkyProfile.dedup_threeSAT _).trans same)
  · have bad : ¬ (∀ r ∈ f, r.length ≤ 3) := fun h =>
      (by assumption : ¬BinaryLookahead.widthTest f = true) (width.mpr h)
    simp [ThreeSAT,bad]

open AutarkyProfile.UniqueBlocks

attribute [local irreducible] image

theorem hard_of_recovery (recover decorate : CNF Nat → CNF Nat)
    (recoverTime : ComputableInPolyTime recover encCNF encCNF)
    (decorateTime : ComputableInPolyTime decorate encCNF encCNF)
    (recoverSat : ∀ f, (recover f).Satisfiable ↔ f.Satisfiable)
    (decorateSat : ∀ f, (decorate f).Satisfiable ↔ f.Satisfiable)
    (sublist : ∀ f, (recover f).Sublist f)
    (shape : ∀ f, DistinctSupports.DistinctThree f → DistinctSupports.DistinctThree (decorate f)) :
    NPHard encCNF {g | (∃ f, g = recover (decorate (BinaryLookahead.reduce f))) ∧ g ∈ ThreeSAT} := by
  apply ThreeSAT_npHard.trans
  refine ⟨recover ∘ decorate ∘ BinaryLookahead.reduce,
    recoverTime.comp (decorateTime.comp BinaryLookahead.reduce_poly),fun f => ?_⟩
  let d := decorate (BinaryLookahead.reduce f)
  have sat : (recover d).Satisfiable ↔ f ∈ ThreeSAT :=
    (recoverSat d).trans ((decorateSat _).trans (BinaryLookahead.reduce_sat f))
  have sh : DistinctSupports.DistinctThree d := shape _ (BinaryLookahead.reduceShape f)
  have width : ∀ r ∈ recover d, r.length ≤ 3 :=
    fun r hr => (sh.1 r ((sublist d).subset hr)).1.le
  constructor
  · intro yes
    exact ⟨⟨f,rfl⟩,width,sat.mpr yes⟩
  · rintro ⟨_,_,yes⟩
    exact sat.mp yes

theorem recovered_range_npHard :
    NPHard encCNF {g | (∃ f, g = step (image (BinaryLookahead.reduce f))) ∧ g ∈ ThreeSAT} :=
  hard_of_recovery step image step_poly image_poly step_sat image_sat step_sublist (fun _ => image_shape)

end CanonicalResidual.GuardDiscovery

#print axioms CanonicalResidual.GuardDiscovery.decideWithGuard_correct
#print axioms CanonicalResidual.GuardDiscovery.recovered_range_npHard
