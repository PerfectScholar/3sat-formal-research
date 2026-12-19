import ResidualLinearPacketSyndromeCutKernelCore

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.Replay

set_option maxHeartbeats 4500000
set_option maxRecDepth 13000

def pathEdges : List Edge := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7)]

def chordEdges : List Edge := [(0,2),(0,4),(0,6),(2,4),(2,6),(4,6)]

def graph : List Edge := chordEdges ++ pathEdges

def board := Fundamental.build graph

def column (e : Edge) : Word := charge board [Fundamental.key e]

def profiles : List (Bool × Bool × Bool) :=
  (List.range 6).map fun i =>
    ((column (1,2)).getD i false,(column (3,4)).getD i false,(column (5,6)).getD i false)

theorem path_realizes_six :
    graph.Nodup ∧ board.length = 6 ∧
      chordEdges.map column = (List.range 6).map (fun i => (List.range 6).map (fun j => j == i)) ∧
      profiles =
        [(true,false,false),(true,true,false),(true,true,true),
         (false,true,false),(false,true,true),(false,false,true)] := by
  decide +kernel

#eval profiles

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.Replay
