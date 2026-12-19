import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathGraphModels

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color)
open ColourApexFold (Graph Proper ShortCycleFree)
open ColourApexFold.SquareParityPadding (Scoped)
open Cofactor (Assignment)

set_option maxHeartbeats 1350000
set_option maxRecDepth 4450

def spaced (bs : Bank) : Graph := ColourApexFold.LargeGirthPadding.pad (graph bs)

def hardGraph (bs : Bank) : Graph := ColourApexFold.DegreeAttachment.attach 4 (spaced bs)

def rawBank (bs : Bank) : CNF Nat := raw (hardGraph bs)

private theorem spaced_scope (bs : Bank) : Scoped (spaced bs) :=
  ColourApexFold.LargeGirthPadding.pad_scoped (scope bs)

private theorem spaced_free (bs : Bank) : ShortCycleFree (spaced bs) :=
  ⟨ColourApexFold.LargeGirthPadding.raw_loopless (scope bs) (no_loop bs),
    ColourApexFold.LargeGirthPadding.raw_no_triangle (scope bs) (no_loop bs),
    ColourApexFold.LargeGirthPadding.raw_no_square (scope bs) (no_loop bs)⟩

theorem hard_free (bs : Bank) : ShortCycleFree (hardGraph bs) :=
  ColourApexFold.DegreeAttachment.attach_short_cycle_free (spaced_scope bs) (spaced_free bs)

theorem hard_dense (bs : Bank) : Dense (hardGraph bs) :=
  ColourApexFold.DegreeAttachment.attach_min_degree 4 (spaced bs)

theorem old_names {bs : Bank} {x : Nat} (used : x ∈ (graph bs).1) : x ∈ (hardGraph bs).1 :=
  ColourApexFold.DegreeAttachment.source_vertex (ColourApexFold.LargeGirthPadding.kept_vertex used)

theorem padding_retains {bs : Bank} (paint : Nat → Color) :
    Proper (graph bs) paint ↔ ∃ extended : Nat → Color,
      Proper (hardGraph bs) extended ∧ ∀ x ∈ (graph bs).1,extended x = paint x := by
  constructor
  · intro good
    obtain ⟨medium,fit,first⟩ := (ColourApexFold.LargeGirthPadding.pad_models_exact (scope bs) paint).mp good
    obtain ⟨last,proper,second⟩ :=
      (ColourApexFold.DegreeAttachment.attach_models_exact (d := 4) (spaced_scope bs) medium).mp fit
    exact ⟨last,proper,fun x hx => (second x (ColourApexFold.LargeGirthPadding.kept_vertex hx)).trans (first x hx)⟩
  · rintro ⟨extended,fit,agrees⟩
    have medium : Proper (spaced bs) extended :=
      (ColourApexFold.DegreeAttachment.attach_models_exact (d := 4) (spaced_scope bs) extended).mpr
        ⟨extended,fit,fun _ _ => rfl⟩
    have original := ColourApexFold.LargeGirthPadding.pad_restrict (scope bs) medium
    intro x hx y hy near
    rw [← agrees x hx,← agrees y hy]
    exact original x hx y hy near

theorem hard_pointwise (bs : Bank) (a : Assignment) :
    (∃ paint : Nat → Color,Proper (hardGraph bs) paint ∧ Anchored paint ∧ Agrees bs paint a) ↔ Holds ([],bs) a := by
  rw [← graph_pointwise bs a]
  constructor
  · rintro ⟨paint,proper,fixed,same⟩
    exact ⟨paint,(padding_retains paint).mpr ⟨paint,proper,fun _ _ => rfl⟩,fixed,same⟩
  · rintro ⟨paint,proper,fixed,same⟩
    obtain ⟨extended,fit,agrees⟩ := (padding_retains paint).mp proper
    exact ⟨extended,fit,fun c => (agrees _ (pole_live bs c)).trans (fixed c),
      fun x hx => (agrees _ (rail_live hx true)).trans (same x hx)⟩

theorem raw_exact (bs : Bank) : (rawBank bs).Satisfiable ↔ Satisfiable ([],bs) := by
  rw [rawBank,ChoiceColourFrame.raw_exact (hard_free bs).noLoop,← graph_sat bs]
  exact (ColourApexFold.DegreeAttachment.attach_exact (spaced_scope bs)).trans
    (ColourApexFold.LargeGirthPadding.pad_exact (scope bs))

theorem raw_declines (bs : Bank) : ChoiceCoherent.attempt (rawBank bs) = none := by
  have alive := old_names (point_in_graph bs)
  exact ChoiceColourFrame.raw_declines (hard_free bs) (hard_dense bs)
    (fun no => List.not_mem_nil (no ▸ alive))

theorem raw_ternary (bs : Bank) : ∀ c ∈ rawBank bs,c.length ≤ 3 := raw_width _

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization
