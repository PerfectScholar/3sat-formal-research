import ResidualAffineBoundarySyndromeGuardPathChoiceFusionNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceFusion.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.WideRelativeCompletion

set_option maxHeartbeats 5800000
set_option maxRecDepth 14500

def colorRow (i : Nat) : Clause Nat :=
  [(3*i,true),(3*i+1,true),(3*i+2,true)]

def conflictRows (i j : Nat) : CNF Nat :=
  [[(3*i,false),(3*j,false)],[(3*i+1,false),(3*j+1,false)],[(3*i+2,false),(3*j+2,false)]]

def binary (sign : Bool) : CNF Nat :=
  conflictRows 0 1 ++ conflictRows 0 2 ++ conflictRows 0 3 ++
    conflictRows 1 2 ++ conflictRows 1 3 ++
    [[(6,false),(9,sign)],[(7,false),(10,false)],[(8,false),(11,false)]]

def wide : CNF Nat := [colorRow 0,colorRow 1,colorRow 2,colorRow 3]

def raw (sign : Bool) : CNF Nat := binary sign ++ wide

def first := (colorRow 0).map fun l => [l]
def second := (colorRow 1).map fun l => [l]

theorem same_unsigned_incidence : (binary false).map (List.map Prod.fst) =
    (binary true).map (List.map Prod.fst) := rfl

theorem single_choice_fixed :
    ChoiceDominance.step (build (binary false)) wide = none ∧
    ChoiceDominance.step (build (binary true)) wide = none := by
  decide +kernel

theorem previous_local_attempts_decline :
    ChoiceDominance.attempt 2 (raw false) = none ∧ ChoiceDominance.attempt 2 (raw true) = none := by
  decide +kernel

theorem previous_pair_limiter_declines :
    PairCompatibility.decideDomains (build (binary false)) (singletonMenus wide) = none ∧
    PairCompatibility.decideDomains (build (binary true)) (singletonMenus wide) = none := by
  decide +kernel

theorem six_paired_choices_three_profiles (s : Bool) :
    let o := build (binary s)
    let ds := singletonMenus wide
    let fullMenu := pairs o first second
    let outer := rest ds first second
    fullMenu.length = 6 ∧ (choose (decorated o outer.flatten fullMenu)).length = 3 ∧
      (encDomains (fullMenu :: outer)).length > (encDomains ds).length ∧
      (gate o ds first second).isSome = true := by
  cases s <;> decide +kernel

theorem raw_distinguishes_one_sign :
    attempt (raw false) = some false ∧ attempt (raw true) = some true := by
  decide +kernel

theorem raw_solves_before_fallback (width localCap cap fallback : Nat) :
    solveCNF width localCap cap fallback (raw false) = some false ∧
      solveCNF width localCap cap fallback (raw true) = some true := by
  simp only [solveCNF,raw_distinguishes_one_sign.1,raw_distinguishes_one_sign.2,Option.orElse_some,and_self]

def resistantBinary : CNF Nat :=
  [[(0,false),(4,false)],[(1,false),(3,false)],[(2,false),(5,false)],
   [(0,false),(6,false)],[(1,false),(8,false)],[(2,false),(7,false)]] ++
    conflictRows 0 3 ++ conflictRows 1 2 ++ conflictRows 1 3 ++ conflictRows 2 3

private def profileCounts (f : CNF Nat) : List Nat :=
  let o := build f
  let ds := singletonMenus wide
  ds.zipIdx.flatMap fun a =>
    ((ds.drop (a.2 + 1)).map fun b => (choose (decorated o (rest ds a.1 b).flatten (pairs o a.1 b))).length)

theorem rewired_pairs_distinguish_all_six :
    profileCounts (binary false) = [3,3,3,3,3,3] ∧ profileCounts resistantBinary = [6,6,6,6,6,6] := by
  decide +kernel

theorem rewired_fixed :
    step (build resistantBinary) (singletonMenus wide) = none := by
  decide +kernel

theorem rewired_has_model : (resistantBinary ++ wide).Satisfiable := by
  refine ⟨fun v => ([0,3,7,11] : List Nat).contains v,?_⟩
  decide +kernel

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceFusion.Controls
