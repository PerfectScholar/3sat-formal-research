import ResidualFourChoiceClauseInputNative

open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput
open Cslib.Logic.PL

def largeName : Nat := 2^128 + 17

def repeated : CNF Nat :=
  [[(largeName,true),(largeName,false),(largeName,true)],
   [(largeName,false)],
   [(largeName,false),(largeName+1,true)],
   [(largeName,false),(largeName+1,false),(largeName+1,false)]]

def forcedConflict : CNF Nat :=
  [[(largeName,true),(1,true),(2,true)],[(largeName,false)],[(1,false)],[(2,false)]]

def malformedWidth : CNF Nat :=
  [[(largeName,true),(1,true),(2,true),(3,true)]]

def cellsReplay : Bool × Bool × Bool × Nat :=
  let table := ClauseInput.compile repeated
  let allowed := read table
  let i : Fin table.length := ⟨0,by change 0 < 4; decide⟩
  let j : Fin table.length := ⟨1,by change 1 < 4; decide⟩
  (allowed i j (false,false) (false,false),
   allowed i j (false,true) (false,false),
   allowed i i (true,true) (true,true), nCells table)

#eval do
  let answers := [solveRaw [],solveRaw [[]],solveRaw repeated,solveRaw forcedConflict,solveRaw malformedWidth]
  if answers != [some true,some false,some true,some false,some false] then
    throw (IO.userError s!"Unexpected raw verdicts: {repr answers}")
  IO.println s!"raw verdicts: {repr answers}"

#eval do
  let outcomes := cellsReplay
  if outcomes != (false,true,false,81) then
    throw (IO.userError s!"Unexpected occurrence cells: {repr outcomes}")
  IO.println s!"occurrence cells: {repr outcomes}"
