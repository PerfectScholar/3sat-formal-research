import ResidualWideRelativePaletteNative

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.Palette.Controls

open Cslib.Logic.PL

def input (agree : Bool) : CNF Nat := [[(7,true)],[(7,agree)]]

def run (agree : Bool) :=
  let s := image (input agree)
  (s.1.map fun v => v.2.length,
    Helly.fromBoard s,(recover s).map fun out => out.1.map (fun v => v.2.length),
    fromBoard s)

/-- info: (([4, 4, 4, 8, 4, 4], none, some [2, 1, 1], some true), [4, 4, 4, 8, 4, 4], none, some [2, 1, 1], some false) -/
#guard_msgs in
#eval (run true,run false)

def breakAuxiliary (s : Board) : Board :=
  let e : Endpoint := (0,paint 0 [])
  (s.1,s.2.filter fun pq => pq != (e,e))

/-- info: true -/
#guard_msgs in
#eval (recover (breakAuxiliary (image (input true)))).isNone

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.Palette.Controls
