import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPadding

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree

def scopes (f : Rows) : List (List Nat) := f.map (List.map Prod.fst)

private theorem relabel_scopes (f : Rows) (name : Nat → Nat) :
    scopes (f.relabel name) = (scopes f).map (List.map name) := by
  simp [scopes,CNF.relabel,Clause.relabel,List.map_map,Function.comp_def]

private theorem scope_vars (f : Rows) : (scopes f).flatten = f.vars := by
  simp [scopes,CNF.vars,List.map_flatten]

theorem padded_scopes {f g : Rows} (same : scopes f = scopes g) : scopes (pad f) = scopes (pad g) := by
  have vars : f.vars = g.vars := by
    rw [← scope_vars f,← scope_vars g,same]
  have onHome : scopes (f.relabel home) = scopes (g.relabel home) := by
    rw [relabel_scopes,relabel_scopes,same]
  unfold pad
  rw [vars]
  simp only [scopes,List.map_append]
  exact congrArg (· ++ _) onHome

theorem matched_stalls :
    ∃ yes no : Rows,scopes yes = scopes no ∧ yes.Satisfiable ∧ ¬ no.Satisfiable ∧
      SignedCover.discover yes = none ∧ SignedCover.discover no = none := by
  obtain ⟨f,linear,noTriangle,same,negative⟩ := Witness.neutral_unsat_mate
  let g := Witness.neutralBoard
  have yes : g.Satisfiable := ⟨fun _ => true,Witness.neutral_uniform true⟩
  exact ⟨pad g,pad f,(padded_scopes same).symm,(pad_exact g).mpr yes,
    fun model => negative ((pad_exact f).mp model),padded_discover_stalls Witness.neutral_shape,
    padded_discover_stalls ⟨linear,noTriangle⟩⟩

#print axioms padded_scopes
#print axioms matched_stalls

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Controls
