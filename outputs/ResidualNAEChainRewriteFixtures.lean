import ResidualNAEChainRewriteNative

namespace CanonicalResidual.NAEChain.Rewrite

open Cslib.Logic.PL

private def chain : CNF Nat := Executable.print (inputs 196,196)
private def left : CNF Nat := [[(0,true),(1,false)]]
private def right : CNF Nat := [[(2,true)]]
private def sample : CNF Nat := left ++ chain ++ right

#guard chain.length = 388
#guard valid (sample,1,14)
#guard locate sample = some (1,14)
#guard (rewrite sample).length = sample.length + 68
#guard (rewrite sample).take 2 = left ++ right
#guard !(valid (left ++ chain ++ [[(196,true)]],1,14))
#guard !(valid (left ++ [[(0,true),(1,true),(196,false)]] ++ chain.drop 1 ++ right,1,14))
#guard rewrite left = left

private def high (r : Clause Nat) : Clause Nat := r.map (fun l => (l.1+2^80,!l.2))
private def highChain : CNF Nat := Executable.print (high (inputs 196),196+2^80)

#guard valid (highChain,0,14)

end CanonicalResidual.NAEChain.Rewrite
