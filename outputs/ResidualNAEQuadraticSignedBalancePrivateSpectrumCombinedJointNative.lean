import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombinedJoint
import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointPairSearchNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.CombinedJoint

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyState encTallyState)
open Global (MaskState encMaskState)
open TallyBank (ValidState)
open TallyBank.Closure (rank rank_poly validFlag validFlag_exact validFlag_poly)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev B := encBool
private abbrev S := encTallyState
private abbrev X := encPair U S
private abbrev O := encOption B

attribute [local irreducible] Combined.step JointPair.Search.choose in
theorem step_poly : ComputableInPolyTime (fun q : Nat×TallyState=>step q.1 q.2) X S := by
  let old := snd U S
  let first := Combined.step_poly
  let pair := optionGetDWithInput JointPair.Search.choose_poly old
  let before := rank_poly.comp old.snd'
  let after := rank_poly.comp first.snd'
  exact ((unary_lt' after before).ite first pair).of_enc_eq (fun _=>by simp [step,Function.comp_apply])

def safeStep (cap : Nat) (s : TallyState) : TallyState := if validFlag cap s then step cap s else s

theorem safe_iterate (cap n : Nat) (s : TallyState) (valid : ValidState cap s) :
    (safeStep cap)^[n] s=(step cap)^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    simp [safeStep,(validFlag_exact cap _).mpr (iterate_valid cap n s valid)]

def run (cap : Nat) (s : TallyState) : TallyState := (safeStep cap)^[rank s.2+1] s

theorem run_eq (cap : Nat) (s : TallyState) (valid : ValidState cap s) : run cap s=close cap s := safe_iterate cap _ s valid

theorem safe_step_poly : ComputableInPolyTime (fun q : Nat×TallyState=>safeStep q.1 q.2) X S :=
  validFlag_poly.ite step_poly (snd U S)

theorem iterate_storage (cap n : Nat) (s : TallyState) (valid : ValidState cap s) :
    (S ((step cap)^[n] s)).length ≤ Combined.stateBits (X (cap,s)).length := by
  obtain ⟨scope,total,domain⟩ := iterate_invariants cap n s valid
  exact Combined.storage_bound cap s _ (iterate_valid cap n s valid) scope total domain

theorem safe_storage (cap n : Nat) (s : TallyState) :
    (S ((safeStep cap)^[n] s)).length ≤ Combined.stateBits (X (cap,s)).length := by
  by_cases yes : validFlag cap s=true
  · rw [safe_iterate cap n s ((validFlag_exact cap s).mp yes)]
    exact iterate_storage cap n s ((validFlag_exact cap s).mp yes)
  · have fixed : safeStep cap s=s := by simp [safeStep,yes]
    rw [Function.iterate_fixed fixed]
    have baseLe : (S s).length≤(X (cap,s)).length := length_le_encPair_right U S (cap,s)
    unfold Combined.stateBits
    omega

theorem run_poly : ComputableInPolyTime (fun q : Nat×TallyState=>run q.1 q.2) X S :=
  iterateWith (par:=Prod.fst) (step:=safeStep) (fst U S)
    (unary_add' (rank_poly.comp (snd U S).snd') (const 1)) (snd U S)
    safe_step_poly Combined.stateBits_poly (fun q n _=>safe_storage q.1 n q.2)

def maskRun (s : MaskState) : TallyState := run (TallyProject.budget s) (Direction.reduce s)

theorem mask_run_exact (s : MaskState) : (∃ a,Direction.Models (maskRun s) a)↔∃ a,Global.MaskModels s a := by
  unfold maskRun
  rw [run_eq _ _ (TallyProject.reduce_valid s),close_exact _ _ (TallyProject.reduce_valid s)]
  exact exists_congr (Direction.reduce_exact s)

theorem mask_run_valid (s : MaskState) : ValidState (TallyProject.budget s) (maskRun s) := by
  unfold maskRun
  rw [run_eq _ _ (TallyProject.reduce_valid s)]
  exact iterate_valid _ _ _ (TallyProject.reduce_valid s)

theorem mask_run_fixed (s : MaskState) : step (TallyProject.budget s) (maskRun s)=maskRun s := by
  unfold maskRun
  rw [run_eq _ _ (TallyProject.reduce_valid s)]
  exact close_fixed _ _

attribute [local irreducible] run Direction.reduce in
theorem mask_run_poly : ComputableInPolyTime maskRun encMaskState S :=
  run_poly.comp (TallyProject.budget_poly.prod Direction.reduce_poly)

def solveMask (s : MaskState) : Option Bool := TallyShadow.solve (TallyProject.budget s) (maskRun s)

theorem solve_mask_exact (s : MaskState) (b : Bool) (hit : solveMask s=some b) : b=true↔∃ a,Global.MaskModels s a :=
  (TallyShadow.solve_exact _ _ b (mask_run_valid s) hit).trans (mask_run_exact s)

attribute [local irreducible] TallyShadow.solve maskRun in
theorem solve_mask_poly : ComputableInPolyTime solveMask encMaskState O :=
  TallyShadow.solve_poly.comp (TallyProject.budget_poly.prod mask_run_poly)

def solveBank (s : State) : Option Bool := solveMask (Global.reduce s)

theorem solve_bank_exact (s : State) (b : Bool) (hit : solveBank s=some b) : b=true↔∃ a,Models s a :=
  (solve_mask_exact (Global.reduce s) b hit).trans (Global.reduce_exact s)

attribute [local irreducible] solveMask Global.reduce in
theorem solve_bank_poly : ComputableInPolyTime solveBank (encPair XORSAT.encoding encBalances) O :=
  solve_mask_poly.comp Global.reduce_poly

#print axioms step_poly
#print axioms safe_storage
#print axioms run_poly
#print axioms mask_run_fixed
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.CombinedJoint
