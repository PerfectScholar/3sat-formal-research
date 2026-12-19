import AffineConditionalSyndromeSharedTreeCliqueLower
import AffineConditionalSyndromeSharedTreeRank

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree.Clique.Replay

set_option maxHeartbeats 3800000
set_option maxRecDepth 12000

def leaf (i : Fin 3) : Tree := .leaf (row i)
def a : Tree := .fork (.fork (leaf 0) (leaf 1)) (leaf 2)
def b : Tree := .fork (leaf 1) (.fork (leaf 2) (leaf 0))

theorem same_input : a.blocks.Perm (blocks 3) ∧ b.blocks.Perm (blocks 3) := by
  decide +kernel

theorem replays :
    a.attempt 2 (zero 3) = none ∧ b.attempt 2 (zero 3) = none ∧
      a.attempt 4 (zero 3) = some true ∧ b.attempt 4 (zero 3) = some true ∧
        checkRanks 1 (a.cuts (zero 3) []) = false ∧ checkRanks 2 (a.cuts (zero 3) []) = true := by
  decide +kernel

#eval a.attempt 2 (zero 3)
#eval b.attempt 2 (zero 3)
#eval a.attempt 4 (zero 3)
#eval b.attempt 4 (zero 3)

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree.Clique.Replay
