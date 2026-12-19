import ResidualWidePairConditionalCapacityGuardProof

namespace CanonicalResidual.WidePairSupport.ConditionalCapacity.Replay

open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences (candidates)
open CachedDenials (key)

def replay : IO Unit := do
  let old := WidePairSupport.learns twoGuards clause
  let before := Capacity.inspect (residual twoGuards (key clause))
  let repaired := Capacity.inspect (residual repair (key clause))
  if old || before != some false || repaired == some false then
    throw (IO.userError s!"Two-guard comparison failed: {repr (old,before,repaired)}")
  let xs := jobs twoGuards
  let grouped := worlds xs
  let p : Job := (key clause,some (residual twoGuards (key clause)))
  let sameWorld : Job := ([],p.2)
  let duplicate := [p,sameWorld]
  let answers := negative duplicate
  if (worlds duplicate).length != 1 || !responds answers p || !responds answers sameWorld then
    throw (IO.userError "Shared processing of identical prepared formulas failed")
  IO.println s!"Two-guard denial: prior path {old}; prepared capacity {repr before}; repeated prepared formula checked once for two keys"
  IO.println s!"Deleting one source collision: {repr repaired} after denying both guards"
  IO.println s!"Candidate slots {(candidates twoGuards).length}; unique denials {xs.length}; unique prepared formulas {grouped.length}"

#eval replay

end CanonicalResidual.WidePairSupport.ConditionalCapacity.Replay
