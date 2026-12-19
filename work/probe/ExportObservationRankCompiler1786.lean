import ResidualAffineObservationRankSharedStackBridge
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne
set_option maxRecDepth 26000
set_option maxHeartbeats 0

def lit (v : Nat) (b : Bool) : Literal Nat := (v,b)
def pair : Nat → Nat → Clause Nat := fun x y => [lit x true,lit y true]
def inputs : List (String × CNF Nat) :=
  [("unit", [[lit 0 true]]), ("negative_unit", [[lit 0 false]]),
   ("binary", [[lit 0 true,lit 1 true]]),
   ("ternary", [[lit 0 true,lit 1 true,lit 2 true]]),
   ("opposite_units", [[lit 0 true],[lit 0 false]]),
   ("mixed_same", [[lit 0 true,lit 1 true,lit 2 true],[lit 0 false,lit 1 false,lit 2 false]]),
   ("implied", [[lit 0 false,lit 1 true],[lit 1 false,lit 2 true],[lit 2 false,lit 0 true]]),
   ("clique_four", [pair 0 1,pair 0 2,pair 0 3,pair 1 2,pair 1 3,pair 2 3]),
   ("forced_x", [[lit 0 true,lit 1 true,lit 2 true],[lit 0 true,lit 1 false,lit 2 true],
      [lit 0 true,lit 1 true,lit 2 false],[lit 0 true,lit 1 false,lit 2 false]]),
   ("parity", [[lit 0 true,lit 1 true,lit 2 true],[lit 0 true,lit 1 false,lit 2 false],
      [lit 0 false,lit 1 true,lit 2 false],[lit 0 false,lit 1 false,lit 2 true]])]
def arr (xs : List String) := "[" ++ String.intercalate "," xs ++ "]"
def renderBool (b : Bool) := if b then "true" else "false"
def dump (p : String × CNF Nat) : String :=
  let q := SharedStack.query p.2
  arr ["\"" ++ p.1 ++ "\"", arr (q.1.map fun e => arr [arr (e.vars.map toString),renderBool e.rhs]),
    arr (q.2.map fun r => arr (r.map fun l => arr [toString l.1,renderBool l.2]))]
#eval IO.FS.writeFile "work/probe/M1786-Geometry.json" (arr (inputs.map dump))