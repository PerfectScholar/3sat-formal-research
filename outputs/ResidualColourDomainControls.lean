import ResidualColourDomainReplay
import ResidualColourLargeGirthPiece

namespace CanonicalResidual.ColourApexFold.ColourDomain.Controls

open CanonicalResidual.ColourApexFold.ColourDomain
open Replay

private abbrev closed := LargeGirthPiece.closed
private abbrev opened := LargeGirthPiece.opened
private abbrev ports : Edge := (3,5)
private def input (g : Graph) : State := (g,initialise g)

private def firstInspection (g : Graph) (same : Bool) : Option Bool :=
  inspect (g,forced (g,seeded (initialise g) ports same))

set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
set_option Elab.async false

private def board0 : Table :=
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(4,0),(4,1),
   (4,2),(5,0),(6,0),(6,1),(6,2),(7,0),(7,1),(7,2),(8,0),(8,1),(8,2),(9,0),
   (9,1),(9,2),(10,0),(10,1),(10,2),(11,0),(11,1),(11,2),(12,0),(12,1),(12,2),(13,0),
   (13,1),(13,2),(14,0),(14,1),(14,2),(15,0),(15,1),(15,2),(16,0),(16,1),(16,2),(17,0),
   (17,1),(17,2),(18,0),(18,1),(18,2),(19,0),(19,1),(19,2),(20,0),(20,1),(20,2),(21,0),
   (21,1),(21,2)]

private def board1 : Table :=
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(4,0),(4,1),
   (4,2),(5,0),(6,1),(6,2),(7,0),(7,1),(7,2),(8,0),(8,1),(8,2),(9,1),(9,2),
   (10,1),(10,2),(11,0),(11,1),(11,2),(12,1),(12,2),(13,0),(13,1),(13,2),(14,0),(14,1),
   (14,2),(15,1),(15,2),(16,1),(16,2),(17,0),(17,1),(17,2),(18,0),(18,1),(18,2),(19,0),
   (19,1),(19,2),(20,1),(20,2),(21,1),(21,2)]

private def board2 : Table :=
  [(0,0),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(4,0),(4,1),(4,2),(5,0),
   (6,1),(6,2),(7,0),(7,1),(7,2),(8,0),(8,1),(8,2),(9,1),(9,2),(10,1),(10,2),
   (11,0),(11,1),(11,2),(12,1),(12,2),(13,0),(13,1),(13,2),(14,0),(14,1),(14,2),(15,1),
   (15,2),(16,1),(16,2),(17,0),(17,1),(17,2),(18,0),(18,1),(18,2),(19,0),(19,1),(19,2),
   (20,1),(20,2),(21,1),(21,2)]

private def board3 : Table :=
  [(0,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(4,0),(4,1),(4,2),(5,0),(6,1),
   (6,2),(7,0),(7,1),(7,2),(8,0),(8,1),(8,2),(9,1),(9,2),(10,1),(10,2),(11,0),
   (11,1),(11,2),(12,1),(12,2),(13,1),(13,2),(14,0),(14,1),(14,2),(15,1),(15,2),(16,1),
   (16,2),(17,0),(17,1),(17,2),(18,0),(18,1),(18,2),(19,0),(19,1),(19,2),(20,1),(20,2),
   (21,1),(21,2)]

private def board4 : Table :=
  [(0,0),(1,1),(1,2),(2,0),(3,0),(4,1),(4,2),(5,0),(6,1),(6,2),(7,0),(8,0),
   (8,1),(8,2),(9,1),(9,2),(10,1),(10,2),(11,0),(11,1),(11,2),(12,1),(12,2),(13,1),
   (13,2),(14,0),(15,1),(15,2),(16,1),(16,2),(17,0),(18,0),(19,0),(19,1),(19,2),(20,1),
   (20,2),(21,1),(21,2)]

private def board5 : Table :=
  [(0,0),(1,1),(1,2),(3,0),(4,1),(4,2),(5,0),(6,1),(6,2),(8,1),(8,2),(9,1),
   (9,2),(10,1),(10,2),(11,1),(11,2),(12,1),(12,2),(13,1),(13,2),(15,1),(15,2),(16,1),
   (16,2),(17,0),(19,1),(19,2),(20,1),(20,2),(21,1),(21,2)]

private def board6 : Table :=
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(4,0),(4,1),
   (4,2),(5,1),(6,0),(6,1),(6,2),(7,0),(7,1),(7,2),(8,0),(8,1),(8,2),(9,0),
   (9,1),(9,2),(10,0),(10,1),(10,2),(11,0),(11,1),(11,2),(12,0),(12,1),(12,2),(13,0),
   (13,1),(13,2),(14,0),(14,1),(14,2),(15,0),(15,1),(15,2),(16,0),(16,1),(16,2),(17,0),
   (17,1),(17,2),(18,0),(18,1),(18,2),(19,0),(19,1),(19,2),(20,0),(20,1),(20,2),(21,0),
   (21,1),(21,2)]

private def board7 : Table :=
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(4,0),(4,1),
   (5,1),(6,0),(6,2),(7,0),(7,1),(7,2),(8,0),(8,1),(8,2),(9,2),(10,1),(10,2),
   (11,0),(11,1),(11,2),(12,1),(12,2),(13,0),(13,1),(13,2),(14,0),(14,1),(14,2),(15,0),
   (15,2),(16,0),(16,2),(17,0),(17,1),(18,0),(18,1),(18,2),(19,0),(19,1),(19,2),(20,1),
   (20,2),(21,1),(21,2)]

private def board8 : Table :=
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(4,0),(4,1),
   (5,1),(6,0),(6,2),(7,0),(7,1),(7,2),(8,0),(8,1),(8,2),(9,2),(10,1),(10,2),
   (11,0),(11,2),(12,1),(12,2),(13,0),(13,1),(13,2),(14,0),(14,1),(14,2),(15,0),(15,2),
   (16,0),(16,2),(17,0),(17,1),(18,0),(18,1),(18,2),(19,1),(19,2),(20,1),(20,2),(21,1),
   (21,2)]

private def board9 : Table :=
  [(0,2),(1,0),(1,1),(1,2),(2,0),(3,0),(4,0),(4,1),(5,1),(6,0),(6,2),(7,0),
   (7,1),(7,2),(8,0),(8,1),(8,2),(9,2),(10,1),(11,0),(11,2),(12,1),(12,2),(13,0),
   (13,1),(14,1),(15,0),(15,2),(16,0),(17,0),(17,1),(18,1),(18,2),(19,1),(19,2),(20,1),
   (20,2),(21,1),(21,2)]

private def board10 : Table :=
  [(0,2),(1,1),(2,0),(3,0),(4,0),(5,1),(6,0),(7,1),(8,0),(9,2),(10,1),(11,0),
   (11,2),(12,1),(14,1),(15,2),(16,0),(17,0),(17,1),(18,2),(19,1),(19,2),(20,2),(21,2)]

private def board11 : Table :=
  [(0,2),(1,1),(1,2),(2,0),(3,0),(4,0),(5,1),(6,0),(6,2),(7,0),(7,1),(8,0),
   (8,1),(9,2),(10,1),(11,0),(11,2),(12,1),(12,2),(13,0),(13,1),(14,1),(15,2),(16,0),
   (17,0),(17,1),(18,1),(18,2),(19,1),(19,2),(20,1),(20,2),(21,2)]

private theorem closedSameSeed : seeded (initialise closed) ports true = board0 := by decide +kernel

private def closedSameRound0 : Round := ⟨board1,.model [15,20,21],[
  .model [13,15,20,21],
  .cycle (1,true) [(2,false),(14,true),(6,false),(20,true),(7,false),(8,true),(1,false)] [(2,true),(12,false),(18,false),(7,true),(8,false),(1,true)],
  .cycle (1,true) [(2,false),(14,true),(6,true),(20,false),(7,false),(8,true),(1,false)] [(2,true),(12,true),(18,false),(7,true),(8,false),(1,true)],
  .model [2,8,10,16,20],
  .model [15,20,21],
  .model [10,12,16,20],
  .model [14,15,16,20],
  .model [1,6,11,13,16,18],
  .model [1,11,13,18,20,21],
  .model [15,20,21],
  .model [12,14,15,16,20],
  .model [15,16,20],
  .model [15,20,21],
  .model [15,20,21],
  .model [15,16],
  .model [10,21],
  .model [15,18,20,21],
  .model [13,14,16],
  .model [12,13,14,21],
  .model [15,20,21],
  .model [1,15,18,20],
  .model [1,10,12,18,20],
  .model [15,20,21],
  .model [15,20,21],
  .model [12,20,21],
  .model [16,20],
  .model [14,15,16,17,20],
  .model [14,16,20],
  .model [6,12,14,21],
  .model [10,20,21],
  .model [15,20,21],
  .model [10,16,17,20],
  .model [2,15,16,18],
  .model [2,10,18,21],
  .model [9,11,12,15,20,21],
  .model [4,7,8,10,12,13,19],
  .model [4,7,8,9,13,15,19],
  .model [16,20],
  .model [12,20,21],
  .model [15,20],
  .model [10,20],
  .model [11,13,15,19,20,21],
  .model [15,20,21],
  .model [15,20,21],
  .model [9,15,20,21],
  .model [2,4,6,8,13,15],
  .model [2,4,8,9,10,13,20],
  .model [12,15,17,20,21],
  .model [10,14,20],
  .model [6,12,14,15],
  .model [10,21],
  .model [15,16],
  .model [10,20],
  .model [15,20]
]⟩

private theorem closedSameCheck0 : checkRound (closed,board0) closedSameRound0 = some board2 := by
  decide +kernel

private theorem closedSameTick0 : tick (fun t => tighten (closed,t)) (true,board0) = (true,board2) :=
  tick_checked closedSameCheck0

private def closedSameRound1 : Round := ⟨board3,.model [13,15,20,21],[
  .model [13,15,20,21],
  .model [10,13,16,20],
  .model [6,12,15,21],
  .model [13,14,15,16,20],
  .empty,
  .empty,
  .model [13,15,20,21],
  .cycle (6,true) [(13,false),(12,true),(18,false),(16,true),(21,false),(14,true),(6,false)] [(13,true),(12,false),(18,true),(16,false),(21,true),(14,false),(6,true)],
  .model [13,15,16,20],
  .model [13,15,20,21],
  .model [13,15,20,21],
  .model [7,14,15,16],
  .model [7,10,14,21],
  .model [6,8,12,15,16],
  .empty,
  .empty,
  .model [13,15,20,21],
  .model [6,7,10,12,14,19],
  .model [7,13,14,15,19,20],
  .model [13,15,20,21],
  .model [13,15,20,21],
  .model [6,12,21],
  .model [13,20,21],
  .model [9,13,14,15,16,20],
  .model [13,14,16,20],
  .model [6,12,14,21],
  .model [7,14,15,16],
  .model [7,10,14,21],
  .model [7,10,14,21],
  .model [7,14,15,16],
  .model [2,9,10,13,20,21],
  .empty,
  .empty,
  .model [13,20,21],
  .model [6,12,21],
  .model [13,15,20],
  .model [13,15,20],
  .model [11,13,15,19,20,21],
  .cycle (2,true) [(14,false),(11,true),(10,false),(15,true),(2,false)] [(14,true),(21,false),(16,true),(19,false),(2,true)],
  .cycle (2,true) [(14,false),(11,true),(10,true),(15,false),(2,false)] [(14,true),(21,true),(16,false),(19,false),(2,true)],
  .model [9,13,15,20,21],
  .empty,
  .empty,
  .model [2,9,10,13,20,21],
  .model [10,13,14,20],
  .model [6,12,14,15],
  .model [7,10,14,21],
  .model [7,14,15,16],
  .model [13,15,20],
  .model [13,15,20]
]⟩

private theorem closedSameCheck1 : checkRound (closed,board2) closedSameRound1 = some board4 := by
  decide +kernel

private theorem closedSameTick1 : tick (fun t => tighten (closed,t)) (true,board2) = (true,board4) :=
  tick_checked closedSameCheck1

private def closedSameRound2 : Round := ⟨board5,.empty,[]⟩

private theorem closedSameCheck2 : checkRound (closed,board4) closedSameRound2 = some board5 := by
  decide +kernel

private theorem closedSameTick2 : tick (fun t => tighten (closed,t)) (true,board4) = (true,board5) :=
  tick_checked closedSameCheck2

private def closedSameRound3 : Round := ⟨board5,.empty,[]⟩

private theorem closedSameCheck3 : checkRound (closed,board5) closedSameRound3 = some board5 := by
  decide +kernel

private theorem closedSameTick3 : tick (fun t => tighten (closed,t)) (true,board5) = (false,board5) :=
  tick_checked closedSameCheck3

theorem closed_same_before_probing : firstInspection closed true = none := by
  have prepared : forced (closed,board0) = board1 := by decide +kernel
  rw [firstInspection,closedSameSeed,prepared]
  exact check_inspect_exact
    (show checkInspect (closed,board1) (.model [15,20,21]) = some none from by decide +kernel)

theorem closed_same_rejected : atPhase (input closed) ports true = some false := by
  change decideState (closed,seeded (initialise closed) ports true) = some false
  rw [closedSameSeed]
  apply decided_from_trace (i := 4) (last := board5) (c := closedSameRound3.check)
  · decide +kernel
  · rw [Function.iterate_succ_apply, closedSameTick0, Function.iterate_succ_apply, closedSameTick1, Function.iterate_succ_apply, closedSameTick2, Function.iterate_succ_apply, closedSameTick3, Function.iterate_zero_apply]
  · decide +kernel

private theorem closedDifferentSeed : seeded (initialise closed) ports false = board6 := by decide +kernel

private def closedDifferentRound0 : Round := ⟨board7,.model [],[
  .model [12,14,18,19],
  .model [6,7,12,17],
  .model [6,11,17,18,19],
  .model [10,12,21],
  .model [15,16],
  .model [2,10,12,16],
  .model [0,11,21],
  .model [13,14,18,19],
  .model [13,14,18,19,20,21],
  .model [],
  .model [18,21],
  .model [14,16],
  .model [],
  .model [13,14],
  .model [14,15,17,21],
  .model [8,12,16,17],
  .model [13,14,18],
  .model [4,12,16],
  .model [7],
  .model [6,7,10,12,14,19],
  .model [14,15],
  .model [],
  .model [16,17],
  .model [7,12,16,17],
  .model [13,14,19],
  .cycle (0,true) [(13,true),(6,false),(14,true),(2,false),(12,true),(13,false),(0,false)] [(16,true),(19,false),(2,true),(12,false),(13,true),(6,false),(14,true),(2,false),(19,true),(16,false),(0,true)],
  .model [4,6,16],
  .model [13,15,17,18],
  .model [13,15,16,18],
  .model [7,10,14,19,21],
  .model [11,15,16,18],
  .model [4,14,15,16],
  .model [7,11,12,16,17],
  .model [0,15,17,18,19],
  .model [13,15,17],
  .model [7,12],
  .model [12,16,17],
  .model [10,18,19],
  .model [10,12,14,18,19],
  .model [11,12],
  .model [13,19],
  .model [7,10,14,19],
  .model [13,14,15],
  .model [2,7,10,13,20],
  .cycle (0,true) [(10,true),(11,false),(14,true),(2,false),(12,true),(13,false),(6,true),(14,false),(11,true),(10,false),(0,false)] [(13,true),(6,false),(14,true),(2,false),(12,true),(13,false),(0,true)],
  .model [11,13,15],
  .model [2,10,12],
  .model [15],
  .model [13,14,15],
  .model [14],
  .model [6,10,14,18,19]
]⟩

private theorem closedDifferentCheck0 : checkRound (closed,board6) closedDifferentRound0 = some board8 := by
  decide +kernel

private theorem closedDifferentTick0 : tick (fun t => tighten (closed,t)) (true,board6) = (true,board8) :=
  tick_checked closedDifferentCheck0

private def closedDifferentRound1 : Round := ⟨board8,.model [17,19],[
  .empty,
  .empty,
  .model [6,11,17,18,19],
  .model [10,12,17,19,21],
  .model [11,15,16],
  .model [11,12,15,16],
  .model [0,11,21],
  .empty,
  .empty,
  .model [17,19],
  .model [17,18,19,21],
  .model [14,17,18,19],
  .model [17,19],
  .model [13,14,17,19],
  .model [11,14,15,17,19,21],
  .model [8,11,12,16],
  .model [13,14,17,18,19],
  .model [11,12,18,19],
  .model [7,17,19],
  .model [6,7,10,12,14,17,19],
  .model [14,15,17,19],
  .model [17,19],
  .model [11,16],
  .empty,
  .model [0,6,12,15,21],
  .model [4,6,16],
  .model [11,13,15,18],
  .model [11,13,15,18,19],
  .model [0,12,14,15,21],
  .model [0,6,14,15,18,21],
  .cycle (0,true) [(10,true),(11,false),(17,true),(19,true),(2,false),(15,true),(10,false),(0,false)] [(16,true),(19,false),(17,false),(11,true),(14,false),(21,true),(16,false),(0,true)],
  .cycle (0,true) [(16,false),(18,true),(7,false),(15,true),(2,false),(12,true),(18,false),(16,true),(0,false)] [(13,true),(12,true),(2,false),(19,true),(16,false),(0,true)],
  .model [0,15,17,18,19],
  .empty,
  .model [7,11,12,19],
  .model [11,12,16],
  .model [10,17,18,19],
  .empty,
  .model [4,6,12,16],
  .model [2,6,10,12],
  .empty,
  .model [11,13,15,19,21],
  .model [0,6,15,17,19],
  .model [0,12,14,15,21],
  .model [2,10,12,17],
  .model [15,17,19],
  .model [13,14,15,17,19],
  .model [14,17,19],
  .model [6,10,14,17,18,19]
]⟩

private theorem closedDifferentCheck1 : checkRound (closed,board8) closedDifferentRound1 = some board9 := by
  decide +kernel

private theorem closedDifferentTick1 : tick (fun t => tighten (closed,t)) (true,board8) = (true,board9) :=
  tick_checked closedDifferentCheck1

private def closedDifferentRound2 : Round := ⟨board10,.empty,[]⟩

private theorem closedDifferentCheck2 : checkRound (closed,board9) closedDifferentRound2 = some board10 := by
  decide +kernel

private theorem closedDifferentTick2 : tick (fun t => tighten (closed,t)) (true,board9) = (true,board10) :=
  tick_checked closedDifferentCheck2

private def closedDifferentRound3 : Round := ⟨board10,.empty,[]⟩

private theorem closedDifferentCheck3 : checkRound (closed,board10) closedDifferentRound3 = some board10 := by
  decide +kernel

private theorem closedDifferentTick3 : tick (fun t => tighten (closed,t)) (true,board10) = (false,board10) :=
  tick_checked closedDifferentCheck3

theorem closed_different_before_probing : firstInspection closed false = none := by
  have prepared : forced (closed,board6) = board7 := by decide +kernel
  rw [firstInspection,closedDifferentSeed,prepared]
  exact check_inspect_exact
    (show checkInspect (closed,board7) (.model []) = some none from by decide +kernel)

theorem closed_different_rejected : atPhase (input closed) ports false = some false := by
  change decideState (closed,seeded (initialise closed) ports false) = some false
  rw [closedDifferentSeed]
  apply decided_from_trace (i := 4) (last := board10) (c := closedDifferentRound3.check)
  · decide +kernel
  · rw [Function.iterate_succ_apply, closedDifferentTick0, Function.iterate_succ_apply, closedDifferentTick1, Function.iterate_succ_apply, closedDifferentTick2, Function.iterate_succ_apply, closedDifferentTick3, Function.iterate_zero_apply]
  · decide +kernel

private theorem openedDifferentSeed : seeded (initialise opened) ports false = board6 := by decide +kernel

private def openedDifferentRound0 : Round := ⟨board7,.model [],[
  .model [12,14,18,19],
  .model [6,7,12,17],
  .model [6,11,17,18,19],
  .model [12,21],
  .model [15],
  .model [12,15,21],
  .model [0,11,21],
  .model [13,14,18,19],
  .model [13,14,18,19,20,21],
  .model [],
  .model [18,21],
  .model [14,16],
  .model [],
  .model [13,14],
  .model [14,15,17,21],
  .model [8,12,16,17],
  .model [13,14,18],
  .model [4,12,16],
  .model [7],
  .model [6,7,10,12,14,19],
  .model [14,15],
  .model [],
  .model [16,17],
  .model [7,12,16,17],
  .model [13,14,19],
  .cycle (0,true) [(13,true),(6,false),(14,true),(2,false),(12,true),(13,false),(0,false)] [(16,true),(19,false),(2,true),(12,false),(13,true),(6,false),(14,true),(2,false),(19,true),(16,false),(0,true)],
  .model [4,6,16],
  .model [13,15,17,18],
  .model [13,15,16,18],
  .model [7,10,14,19,21],
  .model [11,15,16,18],
  .model [4,14,15,16],
  .model [7,11,12,16,17],
  .model [0,15,17,18,19],
  .model [13,15,17],
  .model [7,12],
  .model [12,16,17],
  .model [10,18,19],
  .model [10,12,14,18,19],
  .model [11,12],
  .model [13,19],
  .model [7,10,14,19],
  .model [13,14,15],
  .model [2,7,10,13,20],
  .cycle (0,true) [(10,true),(11,false),(14,true),(2,false),(12,true),(13,false),(6,true),(14,false),(11,true),(10,false),(0,false)] [(13,true),(6,false),(14,true),(2,false),(12,true),(13,false),(0,true)],
  .model [11,13,15],
  .model [2,10,12],
  .model [15],
  .model [13,14,15],
  .model [14],
  .model [6,10,14,18,19]
]⟩

private theorem openedDifferentCheck0 : checkRound (opened,board6) openedDifferentRound0 = some board8 := by
  decide +kernel

private theorem openedDifferentTick0 : tick (fun t => tighten (opened,t)) (true,board6) = (true,board8) :=
  tick_checked openedDifferentCheck0

private def openedDifferentRound1 : Round := ⟨board8,.model [17,19],[
  .empty,
  .empty,
  .model [6,11,17,18,19],
  .model [11,12,19,21],
  .model [11,15],
  .model [12,15,17,19,21],
  .model [0,11,21],
  .empty,
  .empty,
  .model [17,19],
  .model [17,18,19,21],
  .model [14,17,18,19],
  .model [17,19],
  .model [13,14,17,19],
  .model [11,14,15,17,19,21],
  .model [8,11,12,16],
  .model [13,14,17,18,19],
  .model [11,12,18,19],
  .model [7,17,19],
  .model [6,7,10,12,14,17,19],
  .model [14,15,17,19],
  .model [17,19],
  .model [11,16],
  .empty,
  .model [0,6,12,15,21],
  .model [4,6,16],
  .model [11,13,15,18],
  .model [11,13,15,18,19],
  .model [0,12,14,15,21],
  .model [0,6,14,15,18,21],
  .cycle (0,true) [(10,true),(11,false),(17,true),(19,true),(2,false),(15,true),(10,false),(0,false)] [(16,true),(19,false),(17,false),(11,true),(14,false),(21,true),(16,false),(0,true)],
  .cycle (0,true) [(16,false),(18,true),(7,false),(15,true),(2,false),(12,true),(18,false),(16,true),(0,false)] [(13,true),(12,true),(2,false),(19,true),(16,false),(0,true)],
  .model [0,15,17,18,19],
  .empty,
  .model [7,11,12,19],
  .model [11,12,16],
  .model [10,17,18,19],
  .empty,
  .model [4,6,12,16],
  .model [2,6,10,12],
  .empty,
  .model [11,13,15,19,21],
  .model [0,6,15,17,19],
  .model [0,12,14,15,21],
  .model [2,10,12,17],
  .model [15,17,19],
  .model [13,14,15,17,19],
  .model [14,17,19],
  .model [6,10,14,17,18,19]
]⟩

private theorem openedDifferentCheck1 : checkRound (opened,board8) openedDifferentRound1 = some board9 := by
  decide +kernel

private theorem openedDifferentTick1 : tick (fun t => tighten (opened,t)) (true,board8) = (true,board9) :=
  tick_checked openedDifferentCheck1

private def openedDifferentRound2 : Round := ⟨board11,.model [1,6,8,11,17,18,19],[]⟩

private theorem openedDifferentCheck2 : checkRound (opened,board9) openedDifferentRound2 = some board11 := by
  decide +kernel

private theorem openedDifferentTick2 : tick (fun t => tighten (opened,t)) (true,board9) = (true,board11) :=
  tick_checked openedDifferentCheck2

private def openedDifferentRound3 : Round := ⟨board11,.model [1,6,8,11,17,18,19],[]⟩

private theorem openedDifferentCheck3 : checkRound (opened,board11) openedDifferentRound3 = some board11 := by
  decide +kernel

private theorem openedDifferentTick3 : tick (fun t => tighten (opened,t)) (true,board11) = (false,board11) :=
  tick_checked openedDifferentCheck3

theorem opened_different_before_probing : firstInspection opened false = none := by
  have prepared : forced (opened,board6) = board7 := by decide +kernel
  rw [firstInspection,openedDifferentSeed,prepared]
  exact check_inspect_exact
    (show checkInspect (opened,board7) (.model []) = some none from by decide +kernel)

theorem opened_different_accepted : atPhase (input opened) ports false = some true := by
  change decideState (opened,seeded (initialise opened) ports false) = some true
  rw [openedDifferentSeed]
  apply decided_from_trace (i := 4) (last := board11) (c := openedDifferentRound3.check)
  · decide +kernel
  · rw [Function.iterate_succ_apply, openedDifferentTick0, Function.iterate_succ_apply, openedDifferentTick1, Function.iterate_succ_apply, openedDifferentTick2, Function.iterate_succ_apply, openedDifferentTick3, Function.iterate_zero_apply]
  · decide +kernel

theorem different_phases_share_two_rounds :
    let c := seeded (initialise closed) ports false
    let o := seeded (initialise opened) ports false
    tighten (closed,c) = tighten (opened,o) ∧
      tighten (closed,tighten (closed,c)) = tighten (opened,tighten (opened,o)) := by
  dsimp only
  rw [closedDifferentSeed,openedDifferentSeed,
    check_round_exact closedDifferentCheck0,check_round_exact openedDifferentCheck0,
    check_round_exact closedDifferentCheck1,check_round_exact openedDifferentCheck1]
  exact ⟨rfl,rfl⟩

theorem closed_pair_rejects : atPair (input closed) ports = some false := by
  simp only [atPair,closed_same_rejected,closed_different_rejected]
  rfl

theorem opened_pair_accepts : atPair (input opened) ports = some true := by
  have accepted := opened_different_accepted
  rcases h : atPhase (input opened) ports true with _ | b
  · simp [atPair,h,accepted,combine]
  · cases b <;> simp [atPair,h,accepted,combine]

private theorem cuts {g : Graph} (a : 3 ∈ g.1) (b : 5 ∈ g.1) : ports ∈ TileScan.orderedCuts g :=
  TileScan.orderedCuts_complete a b (by decide)

theorem closed_solved : solveGraph closed = some false := by
  have alive : solveGraph closed ≠ none :=
    solve_graph_complete (cuts (by decide +kernel) (by decide +kernel)) closed_pair_rejects
  cases computed : solveGraph closed with
  | none => contradiction
  | some b =>
    have no := LargeGirthPiece.closed_uncolourable
    cases b
    · rfl
    · exact (no ((solve_graph_exact computed).mp rfl)).elim

theorem opened_solved : solveGraph opened = some true := by
  have alive : solveGraph opened ≠ none :=
    solve_graph_complete (cuts (by decide +kernel) (by decide +kernel)) opened_pair_accepts
  cases computed : solveGraph opened with
  | none => contradiction
  | some b => rw [(solve_graph_exact computed).mpr LargeGirthPiece.opened_colourable]

end CanonicalResidual.ColourApexFold.ColourDomain.Controls
