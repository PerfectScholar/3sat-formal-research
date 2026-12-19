import ResidualWidePairIndexedProbing
import ResidualWidePairReificationConditioningReplay

namespace CanonicalResidual.WidePairSupport.IndexedProbing.Replay

open Cslib.Logic.PL
open CanonicalResidual.WidePairSupport.Reification.Conditioning.Replay (input target branch_sat)

set_option maxHeartbeats 1650000
set_option maxRecDepth 15000

def cube : CNF Nat := [false,true].flatMap fun a => [false,true].flatMap fun b =>
  [false,true].map fun c => [(0,a),(1,b),(2,c)]

theorem cube_unsat : ¬ cube.Satisfiable := by
  rintro ⟨a,model⟩
  let denied : Clause Nat := [(0,!a 0),(1,!a 1),(2,!a 2)]
  have available : ∀ b : Bool, b ∈ [false,true] := by intro b; cases b <;> simp
  have used : denied ∈ cube := List.mem_flatMap.mpr ⟨!a 0,available _,
    List.mem_flatMap.mpr ⟨!a 1,available _,List.mem_map.mpr ⟨!a 2,available _,rfl⟩⟩⟩
  have holds := (CNF.eval_eq_true_iff ..).mp model denied used
  simp [denied,Clause.eval_cons] at holds

theorem positive_raw_sat : input.Satisfiable := by
  obtain ⟨a,model⟩ := branch_sat
  rw [CNF.eval_restrictList] at model
  exact ⟨_,model⟩

def verify : IO Unit := do
  let old := Capacity.inspect input
  let entries := report input
  let yes := afterReport input entries
  let inputVerdict := decideCNF 0 0 input
  if old != none || yes != some true || inputVerdict != some true || !entries.contains (target,some true) then
    throw (IO.userError s!"Unexpected SAT control: {repr (old,yes,inputVerdict,entries)}")
  IO.println s!"Raw SAT control: {repr old} before the batch; {repr inputVerdict} at the new raw entry; {entries.length} singleton queries"
  IO.println s!"First SAT report (zero-based): {repr (entries.findIdx? fun r => r.2 == some true)}"
  let oldCube := Capacity.inspect cube
  let cubeEntries := report cube
  let cubeVerdict := afterReport cube cubeEntries
  let rawCube := decideCNF 0 0 cube
  if oldCube != none || cubeVerdict != some false || rawCube != some false || (units cubeEntries).length != 6 then
    throw (IO.userError s!"Unexpected cube control: {repr (oldCube,cubeVerdict,rawCube,cubeEntries)}")
  IO.println s!"Raw cube control: {repr oldCube} before the batch; {repr rawCube} at the new raw entry; {(units cubeEntries).length} learned units"

#eval verify

end CanonicalResidual.WidePairSupport.IndexedProbing.Replay
