import ResidualImplicationSyndromeLeafMessagesRaw

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.Batch.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)

def small : Query := ([],[[(0,true),(3,true)]])

def dependent : Query :=
  ([⟨[0,1,2],false⟩], [[(0,true),(1,true)],[(0,false),(2,true)]])

#guard report 0 small [0] == some (true,[])
#guard report 0 dependent [0] == some (true,[])
#guard report 0 dependent [] == none
#guard decide 0 [small,dependent] == none
#guard decide 0 [dependent,small] == some true

#eval (report 0 dependent [0],report 0 dependent [],
  decide 0 [small,dependent],decide 0 [dependent,small])

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.Batch.Replay
