import ResidualPrivateLinkCoreRecoveryNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered.Controls

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope.SharedBinaryProbeClosure
open PinSummary.ExteriorScope.GuardMiddleCut
open PinSummary.ExteriorScope

set_option maxHeartbeats 2350000
set_option maxRecDepth 10000

attribute [local irreducible] SharedBinaryProbeClosure.close TwoSAT.solve

private theorem common_literal_sat {f : CNF Nat} {l : Literal Nat} (active : l.1 ∈ f.distinctVars)
    (common : ∀ r ∈ f, l ∈ r) : SharedBinaryProbeClosure.run f = some true := by
  let a : Nat → Bool := fun _ => l.2
  let c : Clause Nat := [(l.1,!l.2)]
  let g := SharedBinaryProbeClosure.close f
  have model : f.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (Clause.eval_eq_true_iff ..).mpr ⟨l,common r hr,rfl⟩
  have closed : g.eval a = true := by
    simpa only [g,SharedBinaryProbeClosure.close] using rounds_sound model (pool f).length
  have thin : Thin g := by
    simpa only [g,SharedBinaryProbeClosure.close] using rounds_width f (pool f).length
  have candid : c ∈ pool f := (BinaryCoreSummary.catalog_spec _ _).mpr
    ⟨by simp [c],fun k hk => by
      obtain rfl := List.mem_singleton.mp hk
      exact active⟩
  have off : c.eval a = false := by
    cases h : l.2 <;> simp [c,a,Clause.eval_cons,Literal.eval,h]
  have seeded : (GuardedPrivateEnvelope.assume g c).eval a = true := by
    simp [GuardedPrivateEnvelope.assume,CNF.eval_append,AffineCertificate.assumptions_false off,closed]
  have aModel := prepared_forward thin c seeded model
  have binarySat := (TwoSAT.solve_eq_true_iff (prepared f g c)).mpr ⟨prepared_width thin c,⟨a,aModel⟩⟩
  have unit : [l] ∈ GuardedPrivateEnvelope.assume g c := by
    rcases l with ⟨x,b⟩
    simp [GuardedPrivateEnvelope.assume,AffineCertificate.assumptions,c]
  have all (w : Nat → Bool) (h : (prepared f g c).eval w = true) : f.eval w = true := by
    have old := (Bool.and_eq_true_iff.mp (by simpa only [prepared,CNF.eval_append] using h :
      ((GuardedPrivateEnvelope.assume g c).eval w && (retained
        (GuardImplicationTable.build (GuardedPrivateEnvelope.assume g c)) f).eval w) = true)).1
    have fixed := (CNF.eval_eq_true_iff ..).mp old [l] unit
    have bit : w l.1 = l.2 := by simpa [Clause.eval_cons,Literal.eval] using fixed
    exact (CNF.eval_eq_true_iff ..).mpr (fun r hr => (Clause.eval_eq_true_iff ..).mpr ⟨l,common r hr,bit⟩)
  have exactCert := (BinaryExactClosurePackets.check_exact (prepared_width thin c)).mpr all
  have accepted : (pool f).any (certifies f g) = true :=
    List.any_eq_true.mpr ⟨c,candid,Bool.and_eq_true_iff.mpr ⟨binarySat,exactCert⟩⟩
  have direct := (TwoSAT.solve_eq_true_iff g).mpr ⟨thin,⟨a,closed⟩⟩
  change (if !TwoSAT.solve g then some false else if (pool f).any (certifies f g)
    then some true else none) = some true
  simp [direct,accepted]

private abbrev sample : CNF Nat := Barrier.acceptingSource

private theorem sampleSat : sample ∈ EUThreeSAT :=
  ⟨(EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel),⟨fun _ => true,by decide +kernel⟩⟩

theorem accepts_previous_unresolved :
    run (sourceImage sample) = some true ∧ Saturation.run (sourceImage sample) = none := by
  have exactSource : Barrier.source sample = sample := by decide +kernel
  have good : SharedBinaryProbeClosure.run sample = some true := by
    apply common_literal_sat (l := (0,true))
    · decide +kernel
    · intro r used
      have same : r = [(0,true),(1,true),(2,true)] := List.mem_singleton.mp used
      simp [same]
  have yes : runRecovered 0 (sourceImage sample) = some true := by
    rw [runRecovered_sourceImage,exactSource,good]
  exact ⟨by simp [run,yes],source_sat_unresolved sampleSat⟩

theorem malformed_none : recover 0 ([[]] : CNF Nat) = none := by decide +kernel

#eval
  let raw := sourceImage sample
  (raw.length,(readBody raw).length,readSource raw)

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered.Controls
