import ResidualChoiceBundleCompiledParityMarks
import ResidualChoiceBundleCompiledParityMenuTables

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledParity

open ConflictTransversal ConflictTransversal.ClassRelaxation
open Interface (Cell)

set_option maxHeartbeats 44000000 in
set_option maxRecDepth 36000 in
private theorem pairs_exact : pool frozen = pairs := by
  unfold pool
  rw [marks_exact]
  decide +kernel

set_option maxHeartbeats 17000000 in
set_option maxRecDepth 18000 in
private theorem groups_exact : groups frozen = raw.map Prod.fst := by
  unfold groups paired
  rw [pairs_exact]
  decide +kernel

set_option maxHeartbeats 42000000 in
set_option maxRecDepth 29000 in
theorem raw_exact : family frozen = raw := by
  unfold family bundles
  rw [groups_exact,marks_exact,pairs_exact]
  decide +kernel


end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledParity
