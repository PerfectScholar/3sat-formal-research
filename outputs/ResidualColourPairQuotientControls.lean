import ResidualColourPairQuotientCertificates

namespace CanonicalResidual.ColourApexFold.PairQuotient.Controls

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

set_option maxHeartbeats 18000000
set_option maxRecDepth 6144

attribute [local irreducible] dead probe step run

def diamonds : Graph := (List.range 7,
  [(0,3),(0,4),(1,3),(1,4),(1,5),(1,6),(2,5),(2,6),(3,4),(5,6)])

def firstMerge : Graph := ([0,2,3,4,5,6],[(0,3),(0,4),(0,5),(0,6),(2,5),(2,6),(3,4),(5,6)])
def secondMerge : Graph := ([0,3,4,5,6],[(0,3),(0,4),(0,5),(0,6),(3,4),(5,6)])

private theorem first_merge_eq : normalize (identify diamonds (0,1)) = firstMerge := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem second_merge_eq : normalize (identify firstMerge (0,2)) = secondMerge := by
  apply beq_iff_eq.mp
  decide +kernel

private def chainModel (v : Nat) : Fin 3 :=
  if ([3,5] : List Nat).contains v then 1 else if ([4,6] : List Nat).contains v then 2 else 0

private theorem chain_proper {g : Graph} (checked : g.2.all (fun e => chainModel e.1 != chainModel e.2) = true) :
    Colourable g 3 := by
  have sep (e : Edge) (used : e ∈ g.2) : chainModel e.1 ≠ chainModel e.2 :=
    bne_iff_ne.mp (List.all_eq_true.mp checked e used)
  refine ⟨chainModel,fun u _ v _ edge => ?_⟩
  rcases adjacent_iff.mp edge with first | next
  · exact sep (u,v) first
  · exact (sep (v,u) next).symm

theorem diamonds_satisfiable : Colourable diamonds 3 := chain_proper (by decide +kernel)

private theorem dead_false_of_model {g : Graph} (model : Colourable g 3) : dead g = false :=
  Bool.eq_false_iff.mpr (fun hit => dead_sound hit model)

theorem distant_before_merge : adjacent diamonds 0 2 = false ∧
    diamonds.1.any (fun v => adjacent diamonds 0 v && adjacent diamonds 2 v) = false := by
  constructor <;> decide +kernel

theorem first_diamond_contracts : step diamonds = some firstMerge := by
  have live : dead diamonds = false := dead_false_of_model diamonds_satisfiable
  have first : (candidates diamonds).head? = some (0,1) := by apply beq_iff_eq.mp; decide +kernel
  have different : dead (addEdge diamonds (0,1)) = true :=
    dead_from_three (a := 0) (1,1) (3,3) (4,4) (by decide +kernel) (by decide +kernel)
  have same : dead (identify diamonds (0,1)) = false := dead_false_of_model (chain_proper (by decide +kernel))
  exact step_from_head live first (by simp [probe,different,same,first_merge_eq])

theorem second_diamond_contracts : step firstMerge = some secondMerge := by
  have live : dead firstMerge = false := dead_false_of_model (chain_proper (by decide +kernel))
  have first : (candidates firstMerge).head? = some (0,2) := by apply beq_iff_eq.mp; decide +kernel
  have different : dead (addEdge firstMerge (0,2)) = true :=
    dead_from_three (a := 0) (2,2) (5,5) (6,6) (by decide +kernel) (by decide +kernel)
  have same : dead (identify firstMerge (0,2)) = false := dead_false_of_model (chain_proper (by decide +kernel))
  exact step_from_head live first (by simp [probe,different,same,second_merge_eq])

theorem diamonds_reduced_remains_satisfiable : Colourable secondMerge 3 := by
  have scope : ScopedEdges diamonds := by
    have checked : diamonds.2.all (ApexLift.inScope diamonds.1) = true := by decide +kernel
    intro e used
    simpa only [ApexLift.inScope,Bool.and_eq_true_iff,List.contains_iff_mem] using List.all_eq_true.mp checked e used
  have firstStep : Feasible (step diamonds) := (step_exact scope).mpr diamonds_satisfiable
  rw [first_diamond_contracts] at firstStep
  have first : Colourable firstMerge 3 := firstStep
  have firstScoped : ScopedEdges firstMerge := first_merge_eq ▸ normalize_scoped (identify diamonds (0,1))
  have again : Feasible (step firstMerge) := (step_exact firstScoped).mpr first
  rw [second_diamond_contracts] at again
  exact again

end CanonicalResidual.ColourApexFold.PairQuotient.Controls
