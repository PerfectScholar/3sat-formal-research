import ResidualColourPaletteBoundaryGateWitnessFunctionalReach

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Controls

open Cslib.Logic.PL Cslib.Complexity
open Support (Scope)

set_option maxHeartbeats 2700000
set_option maxRecDepth 6500

def key (u k : Nat) : Nat := 3*u+k

def rows : CNF Nat := (List.range 4).map fun u => (List.range 3).map fun k => (key u k,true)

def denial (u v p q : Nat) : Clause Nat := [(key u p,false),(key v q,false)]

def sameColor (u v : Nat) : CNF Nat :=
  (List.range 3).flatMap fun p => ((List.range 3).filter (· != p)).map (denial u v p)

def differentColor (u v : Nat) : CNF Nat := (List.range 3).map fun p => denial u v p p

def source (contradiction cut : Bool) : CNF Nat :=
  rows ++ sameColor 0 1 ++ (if cut then [] else sameColor 1 2) ++ sameColor 2 3 ++
    [denial 0 2 0 0,denial 1 3 0 0] ++ (if contradiction then differentColor 0 3 else [denial 0 3 0 0])

def domain (f : CNF Nat) : Scope := ((Support.setup f).1.1,WitnessSplit.trim (Support.setup f).1)

def paletteModel (v : Nat) : Bool := v%3 == (if v/3 < 2 then 1 else 2)

theorem positive_entry : attempt (WitnessSplit.prepare (source false false)) = some true := by
  decide +kernel

theorem negative_entry : attempt (WitnessSplit.prepare (source true false)) = some false := by
  decide +kernel

theorem cut_entry_declines : attempt (WitnessSplit.prepare (source true true)) = none := by
  decide +kernel

theorem cut_model : (source true true).eval paletteModel = true := by decide +kernel

theorem same_functional_links :
    arcs ((domain (source false false)).1,(domain (source false false)).2.zipIdx) =
      arcs ((domain (source true false)).1,(domain (source true false)).2.zipIdx) := by
  decide +kernel

theorem closing_edge_not_functional :
    let d := domain (source true false)
    let rs := d.2.zipIdx
    functional ((d.1,rs[0]?.getD ([],0)),rs[3]?.getD ([],0)) = false := by decide +kernel

theorem all_pairs_have_compatible_options :
    let d := domain (source true false)
    (d.2.all fun u => d.2.all fun v => u.any fun p => v.any fun q =>
      Support.allowedPair d.1 p q) = true := by decide +kernel

theorem previous_component_check_declines :
    WitnessSplit.attempt (WitnessSplit.prepare (source true false)) = none := by decide +kernel

theorem positive_model_exists : (source false false).Satisfiable :=
  (attempt_exact positive_entry).mp rfl

theorem negative_is_unsatisfiable : ¬ (source true false).Satisfiable := by
  intro yes
  exact Bool.false_ne_true ((attempt_exact negative_entry).mpr yes)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Controls
