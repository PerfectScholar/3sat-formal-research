import ResidualGuardedParityDelayedSyndromePeriodBarrier
import ResidualGuardedParityStreamsNativeBarrier
import ResidualAffineClauseLearningNative

/-! Binary polynomial reduction for recognition of a prescribed affine-union period. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.PeriodBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encNames encSystem)
open AffineClauseLearning (pin)

abbrev encFactor := encPair encNames (encList encSystem)
private abbrev encLit := BatchBinary.encLit
private abbrev encClause := BatchBinary.encRow

private theorem shiftLabel_poly :
    ComputableInPolyTime (fun l : Literal Nat => l.1+1) encLit encNat :=
  binary_add' (fst encNat encBool) (const 1)

private theorem refuteLiteral_poly : ComputableInPolyTime refuteLiteral encLit encLit :=
  shiftLabel_poly.prod (bool_not.comp (snd encNat encBool))

private theorem refuteClause_poly : ComputableInPolyTime refuteClause encClause encSystem :=
  cons' (const _) (map (AffineClauseLearning.pin_poly.comp refuteLiteral_poly))

theorem encode_poly : ComputableInPolyTime encode encCNF encFactor := by
  have scopes := flatMapWithInput (f := fun (_ : CNF Nat) c => c.map (fun l => l.1+1))
    (id' (encIn := encCNF)) ((map shiftLabel_poly).comp (snd encCNF encClause))
  have first := cons' (const 0) scopes
  have second := cons' (const [pin (0,false)]) (map refuteClause_poly)
  exact first.prod second

def reduce (f : CNF Nat) : Factor := encode (Barrier.prepare f)

theorem reduce_poly : ComputableInPolyTime reduce encCNF encFactor :=
  encode_poly.comp (AffinePropagationBarrier.admissible_poly.ite id' (const _))

theorem reduce_exact (f : CNF Nat) : UnitPeriod (reduce f) ↔ f ∉ ThreeSAT :=
  (period_exact _).trans (not_congr (Barrier.prepare_exact f))

theorem reduce_restricted (f : CNF Nat) :
    Scoped (reduce f) ∧ ∀ S ∈ (reduce f).2, S.length ≤ 4 ∧ ∀ e ∈ S, e.vars.length = 1 :=
  ⟨encode_scoped _,encode_width _ 3 (fun c hc => (Barrier.prepare_valid f c hc).2)⟩

def PeriodRecognition : Set Factor := {f | UnitPeriod f}

theorem period_hardness : coNPHard encFactor PeriodRecognition :=
  ThreeSAT_npHard.compl.trans ⟨reduce,reduce_poly,fun f => (reduce_exact f).symm⟩

theorem P_eq_NP_of_unitPeriod_checker (ask : Factor → Bool)
    (native : ComputableInPolyTime ask encFactor encBool)
    (correct : ∀ f, Scoped f → (∀ S ∈ f.2, S.length ≤ 4 ∧ ∀ e ∈ S, e.vars.length = 1) →
      (ask f = true ↔ UnitPeriod f))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => !ask (reduce f))
  · exact bool_not.comp (native.comp reduce_poly)
  · intro f
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    have here := reduce_restricted f
    exact (not_congr ((correct _ here.1 here.2).trans (reduce_exact f))).trans not_not

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.PeriodBarrier

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.PeriodBarrier.encode_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.PeriodBarrier.period_hardness
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.PeriodBarrier.P_eq_NP_of_unitPeriod_checker
