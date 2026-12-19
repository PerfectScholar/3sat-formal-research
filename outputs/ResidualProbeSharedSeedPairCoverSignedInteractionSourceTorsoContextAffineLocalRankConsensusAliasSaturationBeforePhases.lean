import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawNative
import ResidualAffineBinaryAbsorptionNative

/-! Try exact affine-to-binary recognition before expanding feasible boundary phases. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.BeforePhases

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open PhaseJoin
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 550000

/-- Project only names absent from the ordinary CNF and from the explicitly retained scope. -/
theorem project_visible (s : Mixed) (ports : List Nat) (a : Nat → Bool) :
    (LocalRank.project s ports).1.Holds a ↔
      ∃ w, s.1.Holds w ∧ ∀ v, v ∈ s.2.vars ∨ v ∈ ports → w v = a v := by
  let hidden := AffineAbsorption.hidden (s,ports)
  change (AffineRows.project s.1 hidden).Holds a ↔ _
  rw [AffineRows.project_exact]
  constructor
  · rintro ⟨w,agrees,model⟩
    refine ⟨w,model,?_⟩
    intro v visible
    apply agrees
    rcases visible with ordinary | kept
    · simp [hidden,AffineAbsorption.hidden,ordinary]
    · simp [hidden,AffineAbsorption.hidden,kept]
  · rintro ⟨w,model,visible⟩
    let restored (v : Nat) := if v ∈ hidden then w v else a v
    refine ⟨restored,fun v remains => ite_eq_right remains,?_⟩
    intro e he
    have same : e.vars.map restored = e.vars.map w := by
      apply List.map_congr_left
      intro v hv
      by_cases erased : v ∈ hidden
      · simp [restored,erased]
      · have used := XORSAT.mem_labels.mpr ⟨e,he,hv⟩
        have ordinary : v ∈ s.2.vars ∨ v ∈ ports := by
          by_cases kept : v ∈ ports
          · exact Or.inr kept
          · exact Or.inl (by simpa [hidden,AffineAbsorption.hidden,used,kept] using erased)
        exact (ite_eq_right erased).trans (visible v ordinary).symm
    change (e.vars.map restored).sum = e.rhs
    rw [same]
    exact model e he

theorem project_sat (s : Mixed) (ports : List Nat) :
    Satisfiable (LocalRank.project s ports) ↔ Satisfiable s := by
  constructor
  · rintro ⟨a,core,ordinary⟩
    obtain ⟨w,holds,agrees⟩ := (project_visible s ports a).mp core
    have same : s.2.eval w = s.2.eval a := CNF.eval_congr (fun v hv => agrees v (Or.inl hv))
    exact ⟨w,holds,same.trans ordinary⟩
  · rintro ⟨a,holds,ordinary⟩
    exact ⟨a,(project_visible s ports a).mpr ⟨a,holds,fun _ _ => rfl⟩,ordinary⟩

theorem binary_recognizes {s : Mixed} (thin : ProjectedPins.Binary s.2) :
    (AffineBinaryAbsorption.solveBinary s).isSome = true ↔
      ∃ g, AffineWidthTwo.Narrow g ∧ AffineWidthTwo.Equivalent (LocalRank.project s []).1 g := by
  have all : s.2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (thin r hr)
  rw [← AffineWidthTwo.replace_complete]
  unfold AffineBinaryAbsorption.solveBinary
  rw [ite_eq_left all]
  change ((AffineWidthTwo.replace (LocalRank.project s []).1).map _).isSome = true ↔ _
  cases AffineWidthTwo.replace (LocalRank.project s []).1 <;> simp

def attempt (f : CNF Nat) : Option Bool := AffineBinaryAbsorption.solveBinary (Raw.decode f)

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable :=
  (AffineBinaryAbsorption.solveBinary_exact hit).trans (Raw.decode_sat f)

def solveDecoded (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  (AffineBinaryAbsorption.solveBinary s).orElse fun _ => Saturation.attempt rank cap held width s

theorem solveDecoded_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (hit : solveDecoded rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  cases early : AffineBinaryAbsorption.solveBinary s with
  | none => exact Saturation.attempt_exact (by simpa only [solveDecoded,early,Option.orElse_none] using hit)
  | some answer =>
    have same : answer = b := by simpa only [solveDecoded,early,Option.orElse_some,Option.some.injEq] using hit
    exact same ▸ AffineBinaryAbsorption.solveBinary_exact early

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (solveDecoded rank cap held width (Raw.decode f)).orElse fun _ =>
    Saturation.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  cases early : solveDecoded rank cap held width (Raw.decode f) with
  | none => exact Saturation.solve_cnf_exact (by simpa only [solveCNF,early,Option.orElse_none] using hit)
  | some answer =>
    have same : answer = b := by simpa only [solveCNF,early,Option.orElse_some,Option.some.injEq] using hit
    exact same ▸ (solveDecoded_exact early).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (old : Raw.solveCNF rank cap held width f = some b) : solveCNF rank cap held width f = some b := by
  cases first : attempt f with
  | none =>
    change AffineBinaryAbsorption.solveBinary (Raw.decode f) = none at first
    simpa only [solveCNF,solveDecoded,first,Option.orElse_none,Raw.solveCNF,Raw.attempt] using old
  | some answer =>
    have same : answer = b := Bool.eq_iff_iff.mpr ((attempt_exact first).trans (Raw.solve_cnf_exact old).symm)
    change AffineBinaryAbsorption.solveBinary (Raw.decode f) = some answer at first
    simp only [solveCNF,solveDecoded,first,Option.orElse_some,same]

theorem solve_cnf_from_early {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (early : attempt f = some b) : solveCNF rank cap held width f = some b := by
  change AffineBinaryAbsorption.solveBinary (Raw.decode f) = some b at early
  simp only [solveCNF,solveDecoded,early,Option.orElse_some]

theorem attempt_poly : ComputableInPolyTime attempt encCNF (encOption encBool) :=
  AffineBinaryAbsorption.solveBinary_poly.comp Raw.decode_poly

theorem solve_decoded_poly (rank cap held width : Nat) :
    ComputableInPolyTime (solveDecoded rank cap held width)
      (encPair XORSAT.encoding encCNF) (encOption encBool) :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    AffineBinaryAbsorption.solveBinary_poly (Saturation.attempt_poly rank cap held width)

theorem solve_cnf_poly (rank cap held width : Nat) :
    ComputableInPolyTime (solveCNF rank cap held width) encCNF (encOption encBool) :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly
    ((solve_decoded_poly rank cap held width).comp Raw.decode_poly)
    (Saturation.solve_cnf_poly rank cap held width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.BeforePhases
