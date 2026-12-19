import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullCenteredEnergy
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullCenteredNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
open TallyBank (ValidState)
open Iteration (Feasible)
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
set_option maxHeartbeats 2000000

def energy (k : Nat) (ps : Reports) : Option Bool :=
  let e := compiled ps
  (CliqueBalance.fast e).orElse (fun _=>SignedBalanceAffineFeedbackDirect.unified k e)

theorem energy_exact (k : Nat) (ps : Reports) (b : Bool) (hit : energy k ps=some b) :
    b=true↔Feasible (compiled ps) := by
  cases h : CliqueBalance.fast (compiled ps) with
  | none =>
    exact SignedBalanceAffineFeedbackDirect.unified_exact k (show SignedBalanceAffineFeedbackDirect.unified k (compiled ps)=some b from by
      simpa [energy,h] using hit)
  | some c =>
    have eq : c=b := by simpa [energy,h] using hit
    subst c
    exact CliqueBalance.fast_exact h

def decideReports (k : Nat) (g : Equations) (ps : Reports) : Option Bool :=
  if ps.all (fun p=>live p.2) then
    match energy k ps with
    | none=>none
    | some false=>some false
    | some true=>if g.isEmpty && ps.all (fun p=>tight p.2) then some true else none
  else some false

def solveCentered (k cap : Nat) (s : TallyState) : Option Bool := decideReports k s.1 (reports cap s)

theorem solve_centered_exact (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool)
    (hit : solveCentered k cap s=some b) : b=true↔∃ a,Direction.Models s a := by
  let ps := reports cap s
  by_cases all : ps.all (fun p=>live p.2)=true
  · cases result : energy k ps with
    | none => simp [solveCentered,decideReports,ps,all,result] at hit
    | some c =>
      have exact := energy_exact k ps c result
      cases c with
      | false =>
        have bf : b=false := by simpa [solveCentered,decideReports,ps,all,result] using hit.symm
        subst b
        exact iff_of_false Bool.false_ne_true (fun h=>Bool.false_ne_true (exact.mpr (compiled_sound cap s valid h)))
      | true =>
        by_cases good : (s.1.isEmpty && ps.all (fun p=>tight p.2))=true
        · have bt : b=true := by simpa [solveCentered,decideReports,ps,all,result,good] using hit.symm
          obtain ⟨empty,tightness⟩ := Bool.and_eq_true_iff.mp good
          have zero : s.1=[] := List.isEmpty_iff.mp empty
          subst b
          exact iff_of_true rfl (compiled_complete cap s valid zero tightness (exact.mp rfl))
        · simp [solveCentered,decideReports,ps,all,result,good] at hit
  · have bf : b=false := by simpa [solveCentered,decideReports,ps,all] using hit.symm
    subst b
    exact iff_of_false Bool.false_ne_true (fun ⟨a,fit⟩=>all (model_live cap s valid a fit))

def solve (k cap : Nat) (s : TallyState) : Option Bool :=
  (solveCentered k cap s).orElse (fun _=>Move.solve k cap s)

theorem solve_exact (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool)
    (hit : solve k cap s=some b) : b=true↔∃ a,Direction.Models s a := by
  cases h : solveCentered k cap s with
  | none => exact Move.solve_exact k cap s valid b (by simpa [solve,h] using hit)
  | some c =>
    have eq : c=b := by simpa [solve,h] using hit
    subst c
    exact solve_centered_exact k cap s valid b h

#print axioms energy_exact
#print axioms solve_centered_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered
