import ResidualThreeBoundaryPaddingRecovery
import ResidualLinearEncodingRecovery
import ResidualPrivateLinkCoreSingleScanBarrier
import ResidualAffineEmptyThreeRecoveryNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.TwoTerminal.ThreeBoundaryPadding (pad pad_sat)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
open PinSummary.ExteriorScope.GuardMiddleCut
open PinSummary.ExteriorScope

set_option maxRecDepth 4600
set_option maxHeartbeats 780000

abbrev readBody := TwoTerminal.ThreeBoundaryPadding.Recovery.body

def readSource (f : CNF Nat) : CNF Nat := LinearEncoding.Recovery.readEncoding (readBody f)

def verify (cap : Nat) (f g : CNF Nat) : Bool :=
  EUThreeSAT.syntaxCheck g && AffineEmptyThreeEncoding.Recovery.sameRows f (pad cap (LinearEncoding.encode g))

def recover (cap : Nat) (f : CNF Nat) : Option (CNF Nat) :=
  let g := readSource f
  if verify cap f g then some g else none

theorem recover_sound {cap : Nat} {f g : CNF Nat} (found : recover cap f = some g) :
    f.Satisfiable ↔ g.Satisfiable := by
  change (if verify cap f (readSource f) then some (readSource f) else none) = some g at found
  split at found
  · rename_i accepted
    obtain rfl := (Option.some.inj found).symm
    obtain ⟨wellFormed,matching⟩ := Bool.and_eq_true_iff.mp accepted
    obtain ⟨forward,back⟩ := (AffineEmptyThreeEncoding.Recovery.sameRows_exact ..).mp matching
    have congruent : f.Satisfiable ↔ (pad cap (LinearEncoding.encode (readSource f))).Satisfiable :=
      exists_congr (fun a => by
        simp only [CNF.eval_eq_true_iff]
        exact ⟨fun model r hr => model r (back hr),fun model r hr => model r (forward hr)⟩)
    have shape := (EUThreeSAT.syntaxCheck_iff _).mp wellFormed
    exact congruent.trans ((pad_sat cap (LinearEncoding.encode (readSource f))).trans
      (LinearEncoding.encode_exact (fun r hr => (shape r hr).1)))
  · contradiction

theorem readSource_built (cap : Nat) {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    readSource (pad cap (LinearEncoding.encode f)).dedup = f := by
  rw [readSource,readBody,TwoTerminal.ThreeBoundaryPadding.Recovery.body_pad_dedup]
  exact LinearEncoding.Recovery.read_encode_dedup (fun r hr => (shape r hr).1)

theorem recover_built (cap : Nat) {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    recover cap (pad cap (LinearEncoding.encode f)).dedup = some f := by
  have rows := (AffineEmptyThreeEncoding.Recovery.sameRows_exact
    (pad cap (LinearEncoding.encode f)).dedup (pad cap (LinearEncoding.encode f))).mpr
    ⟨fun _ h => List.mem_dedup.mp h,fun _ h => List.mem_dedup.mpr h⟩
  have wellFormed := (EUThreeSAT.syntaxCheck_iff _).mpr shape
  simp only [recover,readSource_built cap shape,verify,wellFormed,rows,Bool.and_self,ite_true]

theorem recover_sourceImage (f : CNF Nat) : recover 0 (sourceImage f) = some (Barrier.source f) :=
  recover_built 0 (Barrier.source_shape f).1

def runRecovered (cap : Nat) (f : CNF Nat) : Option Bool :=
  (recover cap f).bind SharedBinaryProbeClosure.run

theorem runRecovered_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : runRecovered cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : recover cap f with
  | none => simp [runRecovered,h] at hit
  | some g =>
    have yes : SharedBinaryProbeClosure.run g = some b := by simpa only [runRecovered,h,Option.bind_some] using hit
    exact (SharedBinaryProbeClosure.run_exact yes).trans (recover_sound h).symm

theorem runRecovered_sourceImage (f : CNF Nat) :
    runRecovered 0 (sourceImage f) = SharedBinaryProbeClosure.run (Barrier.source f) := by
  simp only [runRecovered,recover_sourceImage,Option.bind_some]

def run (f : CNF Nat) : Option Bool := (runRecovered 0 f).orElse (fun _ => Saturation.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  cases read : runRecovered 0 f with
  | none => exact Saturation.run_exact (by simpa [run,read] using hit)
  | some a =>
    have eq : a = b := by simpa [run,read] using hit
    exact runRecovered_exact (read.trans (congrArg some eq))

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered
