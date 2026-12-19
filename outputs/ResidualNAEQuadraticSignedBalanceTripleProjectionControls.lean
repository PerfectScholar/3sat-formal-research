import ResidualNAEQuadraticSignedBalanceTripleProjectionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleProjection.Controls

open Constraint (Balances HoldsBalances)
open TripleTable (Ports Pattern)
set_option maxHeartbeats 22000000
set_option maxRecDepth 35000

def boundary : Ports := (0,1,2)
def hidden (p : Pattern) (x : Nat) : Vertices :=
  [(0,true),(1,!p.1),(2,!p.2),(x,true)]

def allPatterns : List Pattern := [(false,false),(false,true),(true,false),(true,true)]

def doubled (ps : List Pattern) : Balances :=
  (ps.zipIdx).flatMap fun (p,i)=>[hidden p (3+2*i),hidden p (4+2*i)]

def incompatible : Balances := doubled allPatterns

def compatible : Balances := doubled [(false,false),(false,true),(true,false)]

theorem each_piece_resolved :
    summarize 3 boundary [hidden (false,false) 3]=some [[(0,true),(1,true),(2,true)]] := by decide +kernel

theorem all_pairs_no_split :
    (BoundarySearch.candidates incompatible).all
      (fun p=>(BoundaryDiscover.split [p.1,p.2] incompatible).length==1)=true := by decide +kernel

theorem triple_split : (BoundaryDiscover.split (ports boundary) incompatible).length=8 := by decide +kernel

theorem triple_compression : (rewriteAt 3 boundary incompatible).map (fun rs=>rs.dedup.length)=some 4 := by decide +kernel

theorem incompatible_decision :
    (rewriteAt 3 boundary incompatible).bind (fun rs=>BoundaryProjection.Closure.solve 3 ([],rs.dedup))=some false := by decide +kernel

theorem compatible_decision :
    (rewriteAt 3 boundary compatible).bind (fun rs=>BoundaryProjection.Closure.solve 3 ([],rs.dedup))=some true := by decide +kernel

#print axioms each_piece_resolved
#print axioms all_pairs_no_split
#print axioms triple_split
#print axioms triple_compression
#print axioms incompatible_decision
#print axioms compatible_decision

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleProjection.Controls
