import ResidualColourPairQuotientCertificates

namespace CanonicalResidual.ColourApexFold.PairQuotient.Controls

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

set_option maxHeartbeats 1250000
set_option maxRecDepth 6144

attribute [local irreducible] dead probe step run

theorem first_round_adds_edge : step source = some enriched := by
  have first : (candidates source).head? = some (0,1) := by apply beq_iff_eq.mp; decide +kernel
  have different : dead (addEdge source (0,1)) = false := enriched_passes_lift
  have same : dead (identify source (0,1)) = true :=
    dead_from_five (g := identify source (0,1)) (a := 0) (8,2) (5,3) (0,2) (6,2) (7,3)
      (by decide +kernel) (by decide +kernel)
  exact step_from_head source_passes_lift first (by simp [probe,different,same,enriched_normal])

theorem second_round_rejects_both : step enriched = none := by
  have first : (candidates enriched).head? = some (0,3) := by apply beq_iff_eq.mp; decide +kernel
  have different : dead (addEdge enriched (0,3)) = true :=
    dead_from_three (g := addEdge enriched (0,3)) (a := 0) (3,1) (0,1) (6,1)
      (by decide +kernel) (by decide +kernel)
  have same : dead (identify enriched (0,3)) = true :=
    dead_from_five (g := identify enriched (0,3)) (a := 0) (0,4) (5,1) (0,1) (5,4) (8,1)
      (by decide +kernel) (by decide +kernel)
  exact step_from_head enriched_passes_lift first (by simp [probe,different,same])

private theorem two_steps {g h : Graph} (first : step g = some h) (second : step h = none) :
    advance^[2] (some g) = none := by
  have start : advance (some g) = some h := first
  have finish : advance (some h) = none := second
  calc
    advance^[2] (some g) = advance (advance (some g)) := rfl
    _ = none := by rw [start,finish]

theorem two_rounds_refute : run source = none := by
  have within : 2 ≤ fuel source := by decide +kernel
  have initial : normalize source = source := by apply beq_iff_eq.mp; decide +kernel
  exact run_none_of_round source within
    ((congrArg (fun s : Graph => advance^[2] (some s)) initial).trans
      (two_steps first_round_adds_edge second_round_rejects_both))

theorem raw_rejected (rank cap held width : Nat) : solveCNF rank cap held width raw = some false := by
  have decoded : Raw.decode raw = encoding source := by apply beq_iff_eq.mp; decide +kernel
  have recognized : readGraph (encoding source) = some source := by apply beq_iff_eq.mp; decide +kernel
  have refuted : rejects source = true := by simp only [rejects,two_rounds_refute,Option.isSome_none,Bool.not_false]
  have hit : attempt (encoding source) = some false := by simp only [attempt,recognized,refuted,ite_true]
  unfold solveCNF
  rw [(congrArg attempt decoded).trans hit,Option.orElse_some]

end CanonicalResidual.ColourApexFold.PairQuotient.Controls
