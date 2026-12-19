import ResidualNAEGridNat

namespace CanonicalResidual

open Cslib.Logic.PL

private def five : CNF Nat := NAEChain.formula 2 5 (NAEChain.inputs 5)

#guard five.length = 6
#guard five.all (fun r => r.length == 3)
#guard five.eval (fun v => v == 0)
#guard !([false,true].any (fun x => [false,true].any (fun y =>
  five.eval (fun v => if v == 5 then x else if v == 6 then y else false))))

private def sampleGrid : NAEGrid.Name 2 → Bool
  | .inl (i,j) => i == 0 && j == 0
  | .inr ((b,_),.inl i) => i.val == if b then 0 else 1
  | .inr ((b,_),.inr i) => decide (i.val ≤ if b then 0 else 1)

#guard (NAEGrid.formula 2).eval sampleGrid
#guard (NAEGrid.formula 2).length = 24
#guard (NAEGrid.formula 9).length = 206
#guard (NAEGrid.formula 9).all (fun r => decide (r.length ≤ 3))

example : (NAEGrid.auxNames 9).card = 76 := NAEGrid.aux_count 9
example : (NAEChain.helpers 81 78).card = 78 := NAEChain.helpers_card 81 78

end CanonicalResidual
