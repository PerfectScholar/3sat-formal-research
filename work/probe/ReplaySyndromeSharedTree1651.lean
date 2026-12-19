import AffineConditionalSyndromeSharedTreeNative
import AffineConditionalSyndromeSharedTreeRank

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree.Replay

open Cslib Cslib.BitString

set_option maxHeartbeats 3600000
set_option maxRecDepth 10000

def base : Bits := [false,false,false,false]
def shared : Bits := [true,false,false,false]
def x : Bits := [false,true,false,false]
def y : Bits := [false,false,true,false]
def z : Bits := [false,false,false,true]

def wideRow (v : Bits) : Options := [base,v,shared]
def narrowRow (v : Bits) : Options := [base,v]
def group (v : Bits) : Tree := .fork (.leaf (wideRow v)) (.leaf (narrowRow v))

def ordered : Blocks := [wideRow x,wideRow y,wideRow z,narrowRow x,narrowRow y,narrowRow z]
def grouped : Tree := .fork (group x) (.fork (group y) (group z))
def target : Bits := [true,true,true,true]

def mismatch : Tree := .fork (.leaf [x,shared]) (.leaf [y,z])

def rankProfile (t : Bits) (out : Blocks) : Tree → List Nat
  | .leaf row => [SharedCut.overlap (t,[row],out)]
  | .fork l r => SharedCut.overlap (t,l.blocks ++ r.blocks,out) ::
      (rankProfile t (r.blocks ++ out) l ++ rankProfile t (l.blocks ++ out) r)

theorem same_blocks : grouped.blocks.Perm ordered := by
  decide +kernel

theorem prefix_spike :
    let afterOne := advance target [base] (wideRow x) (ordered.drop 1)
    (advance target afterOne (wideRow y) (ordered.drop 2)).length = 7 := by
  decide +kernel

theorem comparison :
    run 4 target ordered = none ∧
      rankProfile target [] grouped = [0,1,2,1,1,1,2,1,1,2,1] ∧
      checkRanks 2 (grouped.cuts target []) = true ∧ checkRanks 1 (grouped.cuts target []) = false ∧
      grouped.attempt 4 target = some true ∧ execute ((4,target),grouped.emit []) = some true := by
  decide +kernel

theorem span_pass_and_unsat :
    inSpan mismatch.blocks.flatten base = true ∧ mismatch.attempt 4 base = some false ∧
      execute ((4,base),mismatch.emit []) = some false := by
  decide +kernel

#eval run 4 target ordered
#eval rankProfile target [] grouped
#eval execute ((4,target),grouped.emit [])
#eval execute ((4,base),mismatch.emit [])

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedTree.Replay
