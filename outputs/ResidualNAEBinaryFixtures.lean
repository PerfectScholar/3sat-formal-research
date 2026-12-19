import ResidualNAEBatchBarrier
import ResidualNAEClosureFixtures

/-! Two Fano lines test the local operations without a full preprocessing scan. -/
namespace CanonicalResidual.NAE

private def twoEdges := fano.take 4

#guard (BinaryLookahead.phase twoEdges 2 false).isNone
#guard (BinaryLookahead.phase twoEdges 2 true).isNone
#guard (BatchBinary.run ([],twoEdges.take 2)).isNone
#guard (BatchBinary.run ([],[twoEdges.getD 0 [],twoEdges.getD 2 []])).isNone
#guard (BatchBinary.run ([],twoEdges)).isNone

end CanonicalResidual.NAE
