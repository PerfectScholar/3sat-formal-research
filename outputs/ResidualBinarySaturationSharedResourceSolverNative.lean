
import ResidualBinarySaturationSharedResourceSolver
import ResidualChainResourceSolverNative

namespace CanonicalResidual.LocalBinary.SharedAssembly.ResourceRoute

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open RelationalPorts (Context projectContext_poly)
open TwoTerminal (Names)

set_option maxHeartbeats 1950000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev Ns := encList encNat
private abbrev X := encPair C (encPair Ns C)
private abbrev O := encOption B
private abbrev Answer := encOption Ns
private abbrev J := encPair X Answer
private abbrev K := encPair J Ns

private theorem thin_poly : ComputableInPolyTime thin C C := by
  have engine := ChainMatching.Layout.clean_poly.comp (CompanionCollapse.collapse_poly.comp CompanionSquare.contract_poly)
  exact engine.of_enc_eq (fun _ => rfl)

private theorem checkLift_poly (k : Nat) :
    ComputableInPolyTime (fun p : (Context × Option Names) × Names =>
      if modelEval p.1.1.1 (lift k p.1.1 p.2) then some true else none) K O := by
  let x := fst J Ns
  let request := x.fst'.prod (snd J Ns)
  let restored := (lift_poly k).comp request
  have test := modelEval_poly.comp (x.fst'.fst'.prod restored)
  exact (test.ite (const (some true)) (const none)).of_enc_eq (fun _ => rfl)

theorem withContext_poly (k : Nat) : ComputableInPolyTime (withContext k) X O := by
  have compact := ChainMatching.Layout.layout_poly.comp (thin_poly.comp projectContext_poly)
  have answer := ChainMatching.Resource.report_poly.comp compact
  have finished := optionElimWithInput
    (body := fun (p : Context × Option Names) names =>
      if modelEval p.1.1 (lift k p.1 names) then some true else none)
    (snd X Answer) (const (some false)) (checkLift_poly k)
  have decision := optionElimWithInput
    (body := fun (ctx : Context) (a : Option Names) => a.elim (some false)
      (fun names => if modelEval ctx.1 (lift k ctx names) then some true else none))
    answer (const none) finished
  apply decision.of_enc_eq
  intro ctx
  symm
  let a := ChainMatching.Resource.report (ChainMatching.Layout.layout (thin (projection ctx)))
  change O (a.elim none (fun b => b.elim (some false)
    (fun names => if modelEval ctx.1 (lift k ctx names) then some true else none))) = O (withContext k ctx)
  change _ = O (match a with
    | none => none
    | some none => some false
    | some (some names) => if modelEval ctx.1 (lift k ctx names) then some true else none)
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) C O :=
  ((withContext_poly k).comp (context_poly k)).of_enc_eq (fun _ => rfl)

theorem through_poly (k : Nat) : ComputableInPolyTime (through k) C O := by
  induction k with
  | zero => exact (attempt_poly 0).of_enc_eq (fun _ => rfl)
  | succ k ih =>
    have step := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
      (attempt_poly (k+1)) ih ((optionSome B).comp (snd C B))
    exact step.of_enc_eq (fun f => by cases h : attempt (k+1) f <;> simp [through,h])

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) C O := by
  have engine := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (through_poly k) (SharedAssembly.Witness.run_poly k) ((optionSome B).comp (snd C B))
  exact engine.of_enc_eq (fun f => by cases h : through k f <;> simp [run,h])

#print axioms run_poly

end CanonicalResidual.LocalBinary.SharedAssembly.ResourceRoute
