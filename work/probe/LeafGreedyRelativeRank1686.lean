import ResidualImplicationSyndromeLeafMessagesRaw
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.Batch.RankProbe
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)
def dependent : Query :=
  ([⟨[0,1,2],false⟩], [[(0,true),(1,true)],[(0,false),(2,true)]])
def rank (q : Query) : Nat :=
  (AffineRelativeBasis.select (AffineFrameConsequences.hull q.2) (AffineRelativeBasis.project q).1).length
#eval (rank dependent,rank (pin dependent 0 false),rank (pin dependent 0 true))
end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.Batch.RankProbe
