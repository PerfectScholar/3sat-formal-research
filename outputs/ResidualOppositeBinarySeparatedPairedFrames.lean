import ResidualOppositeBinarySeparatedFixed

namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open ConditionalPartitionParity.Transversal.Range (exterior phaseInput)
open Feedback (Pending queryWith)

set_option maxRecDepth 8500
set_option maxHeartbeats 2500000

def rebuildSnapshot (b : Bool) (p : Query × Pending) : Query :=
  queryWith (phaseBase b p.1,liftPending b p.1 p.2)

def pairedFrames (f : CNF Nat) : Option (Query × Query) :=
  let q := exteriorOnly f
  (completeExterior q).map fun p => (rebuildSnapshot false (q,p),rebuildSnapshot true (q,p))

theorem rebuildSnapshot_exact {q : Query} (scope : located (other low) q)
    {p : Pending} (hit : completeExterior q = some p) (b : Bool) :
    rebuildSnapshot b (q,p) = Feedback.snapshot (phaseBase b q) := by
  change queryWith (phaseBase b q,liftPending b q p) = _
  rw [completeExterior_lifts_fixed scope hit b]
  rfl

theorem exteriorOnly_satisfiable (f : CNF Nat) :
    (∃ a : Assignment, AffineUnitPropagation.Holds (exteriorOnly f) a) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,_,body⟩
    exact ⟨a ∘ exterior,(CNF.eval_relabel ..).symm ▸ body⟩
  · rintro ⟨a,body⟩
    let m (n : Nat) := a (n - 5)
    have same : m ∘ exterior = a := by
      funext n
      simp [m,exterior]
    refine ⟨m,fun _ h => (List.not_mem_nil h).elim,?_⟩
    change (f.relabel exterior).eval m = true
    rwa [CNF.eval_relabel,same]

theorem pairedFrames_exact {f : CNF Nat} {out : Query × Query}
    (hit : pairedFrames f = some out) :
    out = (Feedback.snapshot (phaseInput f false),Feedback.snapshot (phaseInput f true)) := by
  unfold pairedFrames at hit
  cases h : completeExterior (exteriorOnly f) with
  | none => simp [h] at hit
  | some p =>
      have found : (rebuildSnapshot false (exteriorOnly f,p),rebuildSnapshot true (exteriorOnly f,p)) = out := by
        simpa only [h,Option.map_some,Option.some.injEq] using hit
      rw [← found,rebuildSnapshot_exact (exterior_located f) h false,
        rebuildSnapshot_exact (exterior_located f) h true,shell_phase_product f false,shell_phase_product f true]
      rfl

theorem pairedFrames_rejects {f : CNF Nat} (hit : pairedFrames f = none) : ¬ f.Satisfiable := by
  apply mt (exteriorOnly_satisfiable f).mpr
  apply completed_exterior_rejects
  cases h : completeExterior (exteriorOnly f) with
  | none => rfl
  | some p => simp [pairedFrames,h] at hit

end CanonicalResidual.OppositeBinaryBalance.Separated
