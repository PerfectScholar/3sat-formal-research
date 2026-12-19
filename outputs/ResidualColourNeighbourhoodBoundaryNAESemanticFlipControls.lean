import ResidualColourNeighbourhoodBoundaryNAESemanticFlipRaw

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.SemanticFlip

open Cslib.Logic.PL
open Cslib.Complexity (EUThreeSAT)

set_option maxRecDepth 18000
set_option maxHeartbeats 1250000

def trial (last : Bool) : CNF Nat :=
  rejectingSource.take 7 ++ [[(0,true),(1,true),(2,last)]]

private theorem trial_true : trial true = rejectingSource := rfl

private theorem trial_false_sat : (trial false).Satisfiable :=
  ⟨fun _ => false,by decide⟩

private theorem trial_false_source : trial false ∈ EUThreeSAT :=
  ⟨(EUThreeSAT.syntaxCheck_iff _).mp (by decide),trial_false_sat⟩

theorem matched_supports :
    (guarded (trial false)).map (List.map Prod.fst) = (guarded (trial true)).map (List.map Prod.fst) := rfl

theorem matched_probe :
    (guarded (trial false)).head? = some probe ∧ (guarded (trial true)).head? = some probe :=
  ⟨rfl,rfl⟩

theorem matched_raw_counterexamples :
    (raw (trial false)).Satisfiable ∧ (raw (trial true)).Satisfiable ∧
      raw (trial false) ∈ RawCounterexample ∧ raw (trial true) ∉ RawCounterexample := by
  have bad : trial true ∉ EUThreeSAT := fun yes => rejectingSource_unsat (trial_true ▸ yes.2)
  exact ⟨raw_is_sat _,raw_is_sat _,(raw_membership_iff _).mpr trial_false_source,
    fun yes => bad ((raw_membership_iff _).mp yes)⟩

theorem globally_free_despite_local_probe :
    Stable (guarded (trial true)) ∧ ¬ Stable [probe] := by
  have good : Stable (guarded (trial true)) := by
    classical
    by_contra bad
    have live : trial true ∈ EUThreeSAT := (guarded_unstable_iff _).mp bad
    exact rejectingSource_unsat (trial_true ▸ live.2)
  exact ⟨good,probe_locally_noninvariant⟩

def setProbe (a : Nat → Bool) (b : Bool) (x : Nat) : Bool := if x = 2 then b else a x

/-- Dropping the probe row preserves the existential projection on all other names. -/
theorem probe_projection_exact (f : CNF Nat) (a : Nat → Bool) :
    (∃ b : Bool, (image f).evalNAE (setProbe a b) = true) ↔ (body f).evalNAE a = true := by
  have split (m : Nat → Bool) :
      (image f).evalNAE m = true ↔ CNF.evalNAE m [probe] = true ∧ (body f).evalNAE m = true := by
    simp only [image,CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_true]
    tauto
  have retain (b : Bool) : (body f).evalNAE (setProbe a b) = (body f).evalNAE a :=
    CNF.evalNAE_congr (fun x used => ite_eq_right
      (fun eq : x = 2 => body_has_no_probe f (eq ▸ used)))
  constructor
  · rintro ⟨b,yes⟩
    exact (retain b).symm.trans ((split _).mp yes).2
  · intro yes
    refine ⟨!(a 1),(split _).mpr ⟨?_,(retain _).trans yes⟩⟩
    rw [probe,eval_triple_nae]
    cases h : a 1 <;> cases j : a 0 <;> simp [setProbe,Literal.eval,mix,h,j]

#print axioms matched_supports
#print axioms matched_probe
#print axioms matched_raw_counterexamples
#print axioms globally_free_despite_local_probe
#print axioms probe_projection_exact

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.SemanticFlip
