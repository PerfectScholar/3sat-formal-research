import ResidualTwoWideBinaryClosureCached
import ResidualTwoWideBinaryClosureReplay

namespace CanonicalResidual.TwoWideBinaryClosure.Cached.Replay

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (learns wideRows)
open CanonicalResidual.TwoWideBinaryClosure.Replay (stripped gateExample)

set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

private def localControl (polarity : Bool) : Problem :=
  let f := gateExample polarity
  (base f,wideRows f,[[],[(0,false)],[(1,false)],[(2,false)]])

def checkSmall : IO Unit := do
  let absent : CNF Nat := []
  let emptyClause : CNF Nat := [[]]
  let deck : CNF Nat := [[],[(0,false),(0,true)],[(0,true),(0,true)]]
  let oracle := GuardImplicationTable.build []
  let compare (wide : CNF Nat) := deck.all fun q => report (compile oracle wide deck) q == learns oracle wide q
  if !compare absent || !compare emptyClause then
    throw (IO.userError "Empty-family and literal-duplication checks failed")
  let marked : Clause Nat := [(0,false)]
  let dead : Problem := ([[]],[],[marked,marked,[]])
  if step dead [marked] != [marked,marked] || step dead [marked] != TwoWideBinaryClosure.step dead [marked] then
    throw (IO.userError "Dead-frame shortcut changed the ordered candidate multiplicity")
  let neg := localControl true
  let pos := localControl false
  let negFirst := step neg []
  let negSecond := step neg negFirst
  let posFirst := step pos []
  let receipts : Option Bool × Option Bool × Option Bool := (certify neg negFirst,certify neg negSecond,certify pos posFirst)
  if negFirst != TwoWideBinaryClosure.step neg [] || negSecond != TwoWideBinaryClosure.step neg negFirst ||
      posFirst != TwoWideBinaryClosure.step pos [] || receipts != (none,some false,some true) then
    throw (IO.userError s!"Cached round comparisons failed: {repr receipts}")
  IO.println s!"Four-slot controls match the original rounds; first UNSAT-case round, second round and SAT-case round: {repr receipts}"
  IO.println "Empty families, tautological and repeated literals, and the dead-frame duplicate catalog passed"

def checkFull : IO Unit := do
  let p := prepare stripped
  let u := (allNames p.2.1 p.2.2).length
  let start ← IO.monoMsNow
  let verdict := decideCNF 0 0 stripped
  if verdict != some false then
    throw (IO.userError s!"Full raw entry failed on stripped residual: {repr verdict}")
  let stop ← IO.monoMsNow
  IO.println s!"Full stripped residual: {p.2.2.length} candidate slots, {u} literals in the compatibility table, at most {u*u} original compatibility tests per active round, verdict {repr verdict}, elapsed {stop-start} ms"

theorem stripped_decision : decideCNF 0 0 stripped = some false := by
  rw [decideCNF_eq]
  have next := CanonicalResidual.TwoWideBinaryClosure.Replay.stripped_decision 0 0
  simp [TwoWideBinaryClosure.decideCNF,next]

#eval checkSmall
#eval checkFull

end CanonicalResidual.TwoWideBinaryClosure.Cached.Replay
