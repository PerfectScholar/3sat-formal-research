import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationBeforePhases

/-! Replace each exactly binary projected affine component independently. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ComponentBinary

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open PhaseJoin
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 700000
attribute [local irreducible] AffineWidthTwo.replace

def constants (f : XORSAT.System) : XORSAT.System := f.filter fun e => e.vars.isEmpty

def component (f : XORSAT.System) (b : Names) : XORSAT.System := (piece (f,[]) b).1

def translate (f : XORSAT.System) : Mixed :=
  (AffineWidthTwo.replace f).elim (f,[]) fun g => ([],AffineWidthTwo.asCNF g)

def packets (f : XORSAT.System) : List Mixed := (sites f).map (fun b => translate (component f b))

def compress (s : Mixed) : Mixed :=
  let p := LocalRank.project s []
  let pieces := packets p.1
  (constants p.1 ++ pieces.flatMap Prod.fst,p.2 ++ pieces.flatMap Prod.snd)

theorem components_exact (f : XORSAT.System) (a : Nat → Bool) :
    f.Holds a ↔ (constants f).Holds a ∧ ∀ b ∈ sites f, (component f b).Holds a := by
  constructor
  · intro source
    exact ⟨fun e he => source e (List.mem_filter.mp he).1,
      fun b _ e he => source e (List.mem_filter.mp he).1⟩
  · rintro ⟨empty,blocks⟩ e he
    by_cases erased : e.vars = []
    · exact empty e (List.mem_filter.mpr ⟨he,List.isEmpty_iff.mpr erased⟩)
    · obtain ⟨b,hb,seen⟩ := affine_region_cover he erased
      exact blocks b hb e (List.mem_filter.mpr ⟨he,seen⟩)

theorem translate_exact (f : XORSAT.System) (a : Nat → Bool) :
    (translate f).1.Holds a ∧ (translate f).2.eval a = true ↔ f.Holds a := by
  unfold translate
  cases chosen : AffineWidthTwo.replace f with
  | none => simp only [Option.elim_none,CNF.eval_nil,and_true]
  | some g =>
    obtain ⟨same,equiv⟩ := (AffineWidthTwo.replace_spec f g).mp chosen
    have thin : AffineWidthTwo.Narrow g := same ▸ AffineWidthTwo.consequences_narrow f
    simp only [Option.elim_some,AffineSystem.Holds,List.not_mem_nil,false_implies,implies_true,
      true_and,AffineWidthTwo.asCNF_exact thin]
    exact (equiv a).symm

private theorem translate_width (f : XORSAT.System) : ProjectedPins.Binary (translate f).2 := by
  unfold translate
  cases chosen : AffineWidthTwo.replace f with
  | none => simp [ProjectedPins.Binary]
  | some g => exact AffineWidthTwo.asCNF_width g

private theorem packets_exact (f : XORSAT.System) (a : Nat → Bool) :
    AffineSystem.Holds ((packets f).flatMap Prod.fst) a ∧
      CNF.eval a ((packets f).flatMap Prod.snd) = true ↔
      ∀ b ∈ sites f, (component f b).Holds a := by
  simp only [packets,AffineSystem.Holds,CNF.eval_eq_true_iff,List.forall_mem_flatMap,List.forall_mem_map]
  constructor
  · rintro ⟨equations,short⟩ b hb
    exact (translate_exact (component f b) a).mp
      ⟨equations b hb,(CNF.eval_eq_true_iff _ _).mpr (short b hb)⟩
  · intro holds
    exact ⟨fun b hb => ((translate_exact (component f b) a).mpr (holds b hb)).1,
      fun b hb => (CNF.eval_eq_true_iff _ _).mp ((translate_exact (component f b) a).mpr (holds b hb)).2⟩

theorem compress_exact_projected (s : Mixed) (a : Nat → Bool) :
    (compress s).1.Holds a ∧ (compress s).2.eval a = true ↔
      (LocalRank.project s []).1.Holds a ∧ (LocalRank.project s []).2.eval a = true := by
  simp only [compress,AffineRelativeBasis.holds_append,CNF.eval_append,Bool.and_eq_true]
  rw [components_exact (LocalRank.project s []).1 a]
  constructor
  · rintro ⟨⟨empty,partEqns⟩,base,partCNF⟩
    exact ⟨⟨empty,(packets_exact _ _).mp ⟨partEqns,partCNF⟩⟩,base⟩
  · rintro ⟨⟨empty,parts⟩,base⟩
    obtain ⟨equations,short⟩ := (packets_exact _ _).mpr parts
    exact ⟨⟨empty,equations⟩,base,short⟩

theorem compress_sat (s : Mixed) : Satisfiable (compress s) ↔ Satisfiable s :=
  (exists_congr (compress_exact_projected s)).trans (BeforePhases.project_sat s [])

theorem compress_binary {s : Mixed} (width : ProjectedPins.Binary s.2) :
    ProjectedPins.Binary (compress s).2 := by
  intro r used
  change r ∈ s.2 ++ (packets (LocalRank.project s []).1).flatMap Prod.snd at used
  rcases List.mem_append.mp used with base | emitted
  · exact width r base
  · obtain ⟨p,hp,inside⟩ := List.mem_flatMap.mp emitted
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
    exact translate_width _ r inside

theorem compress_affine_membership {s : Mixed} {e : AffineEquation Nat} :
    e ∈ (compress s).1 ↔
      e ∈ constants (LocalRank.project s []).1 ∨
        ∃ b ∈ sites (LocalRank.project s []).1,
          AffineWidthTwo.replace (component (LocalRank.project s []).1 b) = none ∧
          e ∈ component (LocalRank.project s []).1 b := by
  simp only [compress,packets,List.mem_append,List.mem_flatMap,List.mem_map,
    exists_exists_and_eq_and]
  apply or_congr_right
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  unfold translate
  cases result : AffineWidthTwo.replace (component (LocalRank.project s []).1 b) <;> simp

def attemptMixed (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  Saturation.attempt rank cap held width (compress s)

theorem attempt_mixed_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (hit : attemptMixed rank cap held width s = some b) : b = true ↔ Satisfiable s :=
  (Saturation.attempt_exact hit).trans (compress_sat s)

def attempt (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  attemptMixed rank cap held width (Raw.decode f)

theorem attempt_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : attempt rank cap held width f = some b) : b = true ↔ f.Satisfiable :=
  (attempt_mixed_exact hit).trans (Raw.decode_sat f)

def solveDecoded (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  (AffineBinaryAbsorption.solveBinary s).orElse fun _ =>
    (attemptMixed rank cap held width s).orElse fun _ => Saturation.attempt rank cap held width s

theorem solve_decoded_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (hit : solveDecoded rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  cases first : AffineBinaryAbsorption.solveBinary s with
  | some found =>
    have bit : found = b := by simpa only [solveDecoded,first,Option.orElse_some,Option.some.injEq] using hit
    exact bit ▸ AffineBinaryAbsorption.solveBinary_exact first
  | none =>
    cases second : attemptMixed rank cap held width s with
    | some found =>
      have bit : found = b := by simpa only [solveDecoded,first,second,Option.orElse_none,
        Option.orElse_some,Option.some.injEq] using hit
      exact bit ▸ attempt_mixed_exact second
    | none => exact Saturation.attempt_exact (by
        simpa only [solveDecoded,first,second,Option.orElse_none] using hit)

theorem solve_decoded_retains {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (old : BeforePhases.solveDecoded rank cap held width s = some b) :
    solveDecoded rank cap held width s = some b := by
  cases first : AffineBinaryAbsorption.solveBinary s with
  | some found =>
    simpa only [solveDecoded,first,Option.orElse_some,BeforePhases.solveDecoded] using old
  | none =>
    cases second : attemptMixed rank cap held width s with
    | none =>
      simpa only [solveDecoded,first,second,Option.orElse_none,BeforePhases.solveDecoded] using old
    | some found =>
      have same := Bool.eq_iff_iff.mpr ((attempt_mixed_exact second).trans
        (BeforePhases.solveDecoded_exact old).symm)
      simp only [solveDecoded,first,second,Option.orElse_none,Option.orElse_some,same]

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (solveDecoded rank cap held width (Raw.decode f)).orElse fun _ =>
    Saturation.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  cases tested : solveDecoded rank cap held width (Raw.decode f) with
  | none => exact Saturation.solve_cnf_exact (by simpa only [solveCNF,tested,Option.orElse_none] using hit)
  | some answer =>
    have same : answer = b := by simpa only [solveCNF,tested,Option.orElse_some,Option.some.injEq] using hit
    exact same ▸ (solve_decoded_exact tested).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (old : BeforePhases.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  cases tested : solveDecoded rank cap held width (Raw.decode f) with
  | none =>
    have missing : BeforePhases.solveDecoded rank cap held width (Raw.decode f) = none := by
      cases earlier : BeforePhases.solveDecoded rank cap held width (Raw.decode f) with
      | none => rfl
      | some answer =>
        have seen := solve_decoded_retains earlier
        rw [tested] at seen
        cases seen
    simpa only [solveCNF,tested,Option.orElse_none,BeforePhases.solveCNF,missing] using old
  | some answer =>
    have same := Bool.eq_iff_iff.mpr (((solve_decoded_exact tested).trans (Raw.decode_sat f)).trans
      (BeforePhases.solve_cnf_exact old).symm)
    simp only [solveCNF,tested,Option.orElse_some,same]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ComponentBinary
