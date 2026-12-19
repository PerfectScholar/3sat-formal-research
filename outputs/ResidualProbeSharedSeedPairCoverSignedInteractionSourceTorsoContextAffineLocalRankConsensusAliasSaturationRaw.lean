import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturation
import ResidualAffineCertificate

/-! Separate recognized parity equations from their redundant CNF rows before collecting ports. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw

open Cslib.Logic.PL
open PhaseJoin.AffineClauseVolume (Satisfiable)

def remainder (f : CNF Nat) : CNF Nat := f.filter fun row => !AffineCertificate.eligible f row

def decode (f : CNF Nat) : Mixed := ((AffineCertificate.extract f).dedup,remainder f)

private theorem row_of_gateAt {row : Clause Nat} (wide : row.length = 3) :
    row ∈ AffineCertificate.rows (AffineCertificate.gateAt row) := by
  rcases row with _ | ⟨⟨x,a⟩,_ | ⟨⟨y,b⟩,_ | ⟨⟨z,c⟩,rest⟩⟩⟩
  · simp at wide
  · simp at wide
  · simp at wide
  · simp at wide
    subst rest
    cases a <;> cases b <;> cases c <;> simp [AffineCertificate.rows,AffineCertificate.gateAt]

theorem decode_exact (f : CNF Nat) (a : Nat → Bool) :
    (decode f).1.Holds a ∧ (decode f).2.eval a = true ↔ f.eval a = true := by
  constructor
  · rintro ⟨equations,remaining⟩
    apply (CNF.eval_eq_true_iff _ _).mpr
    intro row used
    cases certified : AffineCertificate.eligible f row with
    | false =>
      apply (CNF.eval_eq_true_iff _ _).mp remaining row
      exact List.mem_filter.mpr ⟨used,by simp [certified]⟩
    | true =>
      have offered : AffineCertificate.equation (AffineCertificate.gateAt row) ∈ (decode f).1 :=
        List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨used,certified⟩))
      have parity := (AffineCertificate.rows_equation a _).mpr (equations _ offered)
      have width := beq_iff_eq.mp (Bool.and_eq_true_iff.mp certified).1
      exact (CNF.eval_eq_true_iff _ _).mp parity row (row_of_gateAt width)
  · intro model
    refine ⟨fun e used => AffineCertificate.extract_holds model e (List.mem_dedup.mp used),?_⟩
    apply (CNF.eval_eq_true_iff _ _).mpr
    intro row used
    exact (CNF.eval_eq_true_iff _ _).mp model row (List.mem_filter.mp used).1

theorem decode_sat (f : CNF Nat) : Satisfiable (decode f) ↔ f.Satisfiable :=
  exists_congr (decode_exact f)

def attempt (rankCap phaseCap held width : Nat) (f : CNF Nat) : Option Bool :=
  Saturation.attempt rankCap phaseCap held width (decode f)

theorem attempt_exact {k cap held width : Nat} {f : CNF Nat} {b : Bool}
    (found : attempt k cap held width f = some b) : b = true ↔ f.Satisfiable :=
  (Saturation.attempt_exact found).trans (decode_sat f)

def solveCNF (rankCap phaseCap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt rankCap phaseCap held width f).orElse fun _ =>
    Saturation.solveCNF rankCap phaseCap held width f

theorem solve_cnf_retains {k cap held width : Nat} {f : CNF Nat} {b : Bool}
    (found : Saturation.solveCNF k cap held width f = some b) :
    solveCNF k cap held width f = some b := by
  cases tested : attempt k cap held width f with
  | none => simp [solveCNF,tested,found]
  | some first =>
    have same := Bool.eq_iff_iff.mpr ((attempt_exact tested).trans (Saturation.solve_cnf_exact found).symm)
    simp [solveCNF,tested,same]

theorem solve_cnf_exact {k cap held width : Nat} {f : CNF Nat} {b : Bool}
    (found : solveCNF k cap held width f = some b) : b = true ↔ f.Satisfiable := by
  cases tested : attempt k cap held width f with
  | none => exact Saturation.solve_cnf_exact (by simpa [solveCNF,tested] using found)
  | some prior =>
    have same : prior = b := by simpa [solveCNF,tested] using found
    exact same ▸ attempt_exact tested

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw
