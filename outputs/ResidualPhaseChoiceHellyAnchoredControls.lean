import ResidualPhaseChoiceHellyAnchored

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Anchored.Controls

open BinaryAffine (Lit)
open ChoicePair (Domain Choice State options)

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

private def primary : Lit := (0,true)
private def fallback : Lit := (1,true)
private def pivot : Domain := ([0,1,2,3].map (·,true),0)
private def externalIDs : List Nat := [1,2,3,4]
private def menu (i : Nat) : Domain := ([primary,fallback],i)
private def choices : List Domain := pivot :: externalIDs.map menu

private def directed (cut : Bool) (a b : Choice) : Bool :=
  if a.1 == 0 && b.1 != 0 then b.2 != primary || a.2.1 + 1 != b.1
  else !(cut && a == (1,primary) && b == (2,primary))

private def exampleState (cut : Bool) : State :=
  let pool := options choices
  (choices,pool.flatMap fun a => (pool.filter fun b => directed cut a b && directed cut b a).map (a,·))

private def ordinary (s : State) : Bool :=
  WideRelativeCompletion.PairCompatibility.Helly.scan pivot.1 (options (project s pivot).1) (supports (s.2,pivot))

theorem all_projected_triples_extend_without_the_cut :
    ChoiceHelly.bad (exampleState false).2 pivot (project (exampleState false) pivot) = false := by
  decide +kernel

theorem four_primary_offers_have_no_common_pivot :
    (pivot.1.any fun z => externalIDs.all fun i => supports ((exampleState false).2,pivot) z (i,primary)) = false := by
  decide +kernel

theorem the_anchored_check_detects_the_four_offer_obstruction :
    anchored (exampleState false) pivot = false := by
  decide +kernel

theorem one_missing_edge_enables_the_four_option_projection :
    ordinary (exampleState true) = false ∧ Local.eligible (exampleState true) pivot = false ∧
      anchored (exampleState true) pivot = true := by
  decide +kernel

theorem the_actual_sweep_accepts_after_the_cut :
    (advance (exampleState true)).1.length = 4 ∧ finish (exampleState true) = some false := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Anchored.Controls
