import ResidualImplicationSyndromeScaffoldPeriods
import ResidualImplicationSyndromeGroundedScaffoldReplay

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Replay

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def equal (x y : Nat) : CNF Nat := [[(x,false),(y,true)],[(x,true),(y,false)]]

def aliasFrame : CNF Nat :=
  equal 0 1 ++ equal 1 2 ++ [[(0,false),(2,true)],[(3,true),(4,true)]]

def odd : Query := ([⟨[0,1,2,3,4],true⟩],aliasFrame)
def even : Query := ([⟨[0,1,3,4],false⟩],aliasFrame)
def contradictory : Query := ([⟨[0,1],true⟩,⟨[2,3,4],true⟩],aliasFrame)

def rawOdd : CNF Nat :=
  AffineCertificate.rows (0,1,5,false) ++ AffineCertificate.rows (5,2,6,false) ++
    AffineCertificate.rows (6,3,4,true) ++ aliasFrame

def readsMask (f : CNF Nat) (m : Nat → Bool) : Bool :=
  (directions f).all fun e => (e.vars.map m).sum == e.rhs

def independentFrame : Query := Grounded.Replay.three

def irreducible : Query := ([⟨[0],false⟩,⟨[1],false⟩],[[(0,true),(1,true)]])

def verify : IO Unit := do
  let flips := [readsMask aliasFrame (fun n => Nat.ble n 2),
    readsMask aliasFrame (fun n => n == 0),readsMask aliasFrame (fun n => n == 3)]
  if flips != [true,false,false] then
    throw (IO.userError s!"Whole-frame translation tests: {repr flips}")
  let oddBefore := Joint.attempt odd
  let oddAfter := attempt 0 odd
  let evenRemaining := (reduce even).1.length
  let conflict := attempt 0 contradictory
  let flat := decideCNF 0 0 rawOdd
  if oddBefore.isSome || oddAfter != some true || !(reduce odd).1.isEmpty ||
      evenRemaining == 0 || conflict != some false || flat != some true then
    throw (IO.userError s!"Signed equality controls: {repr (oddBefore,oddAfter,(reduce odd).1.length,evenRemaining,conflict,flat)}")
  IO.println s!"Signed equality controls: {repr (flips,oddBefore,oddAfter,(reduce odd).1.length,evenRemaining,conflict,flat)}"
  let plain := (quotient independentFrame).1.length
  let projected := (reduce independentFrame).1.length
  let old := Grounded.attempt 0 8 independentFrame
  let now := attempt 0 independentFrame
  if plain != 1 || projected != 0 || old.isSome || now != some true then
    throw (IO.userError s!"Private ordinary names and parity: {repr (plain,projected,old,now)}")
  IO.println s!"Private ordinary names and parity: {repr (plain,projected,old,now)}"
  let rankZero := attempt 0 irreducible
  let rankTwo := attempt 2 irreducible
  if (reduce irreducible).1.isEmpty || rankZero == some true || rankTwo != some false then
    throw (IO.userError s!"Irreducible disjunction: {repr ((reduce irreducible).1.length,rankZero,rankTwo)}")
  IO.println s!"Irreducible disjunction: {repr ((reduce irreducible).1.length,rankZero,rankTwo)}"

#eval verify

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Replay
