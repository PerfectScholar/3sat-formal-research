import ResidualGuardedLayerQuotientRecovery

namespace CanonicalResidual.GuardedLayerCut.QuotientRecovery.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 700000
set_option maxRecDepth 24000
attribute [local irreducible] locate

def cut : List Nat := [8,18]

def plain : CNF Nat :=
  [[(105,true),(8,true),(101,false)],[(18,false),(109,true),(105,false)],
   [(8,false),(105,false),(109,true)],[(109,false)],[(101,true)],
   [(101,false),(18,true),(105,true)]]

def aliased : CNF Nat :=
  [[(205,true),(8,true),(101,false)],[(18,false),(109,true),(105,false)],
   [(8,false),(105,false),(109,true)],[(109,false)],[(101,true)],
   [(101,false),(18,true),(205,true)],[(105,false),(205,true)],[(105,true),(205,false)]]

def incompatible : CNF Nat := plain ++ [[(8,true),(18,true)],[(8,false),(18,false)]]

theorem old_label_check_declines : GuardedLayerCut.solveRaw plain = none := by decide +kernel

theorem reordered_labels_decide : decideCut (plain,cut) = some true := by decide +kernel

theorem incompatible_guards_decide : decideCut (incompatible,cut) = some false := by decide +kernel

theorem before_quotient_declines : decideCut (aliased,cut) = none := by decide +kernel

theorem quotient_exposes_path :
    (trace (quotient aliased,cut)).1 = [101,205,109] ∧ decideCut (quotient aliased,cut) = some true := by
  decide +kernel

theorem aliased_decides : solveWith 0 aliased = some true := by
  have found : (locate (quotient aliased)).isSome = true := by
    have used : cut ∈ CoveredPairClosure.candidates (quotient aliased) := by decide +kernel
    cases h : locate (quotient aliased) with
    | none =>
      have no : decideCut (quotient aliased,cut) = none :=
        (List.findSome?_eq_none_iff.mp (show
          (CoveredPairClosure.candidates (quotient aliased)).findSome?
            (fun ns => decideCut (quotient aliased,ns)) = none from by simpa [locate] using h)) cut used
      exact (Option.some_ne_none true (quotient_exposes_path.2.symm.trans no)).elim
    | some b => rfl
  obtain ⟨rev,got⟩ := Option.isSome_iff_exists.mp found
  have sat : aliased.Satisfiable := (quotient_sat aliased).mp ((cut_exact quotient_exposes_path.2).mp rfl)
  cases h : locate aliased with
  | none =>
    have answer : rev = true := (locate_exact got).mpr ((quotient_sat aliased).mpr sat)
    simp [solveWith,route,h,got,answer]
  | some b =>
    have answer : b = true := (locate_exact h).mpr sat
    simp [solveWith,route,h,answer]

end CanonicalResidual.GuardedLayerCut.QuotientRecovery.Controls
