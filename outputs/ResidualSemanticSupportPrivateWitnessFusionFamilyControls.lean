import ResidualSemanticSupportPrivateWitnessFusionFamilyReach

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Controls

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

private def flags {n : Nat} (mask : Nat) : Fin n → Bool := fun i => mask.testBit i.val

-- The kernel theorem root_state identifies this directly with the preprocessed source.
private def fixedRoot (n : Nat) : State := initial (board (scopes n))

private def finalKeys (n : Nat) (ts : State) (mask : Nat) : List Nat :=
  ((run ts (selected (flags (n:=n) mask))).map Prod.snd).mergeSort (· ≤ ·)

private def check (n : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let ts := fixedRoot n
  let masks := List.range (2^n)
  let keys := masks.map (finalKeys n ts)
  let peak := masks.foldl (fun bound m =>
    (prefixes ts (selected (flags (n:=n) m))).foldl (fun peak t => max peak (bits t)) bound) 0
  (keys.length,keys.dedup.length,(encCNF (input n)).length,bits ts,peak)

/-- info: [[0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 4, 5, 6]] -/
#guard_msgs in
#eval (List.range 4).map (finalKeys 2 (fixedRoot 2))

/-- info: [(2, 2, 796, 7352, 8067), (4, 4, 2552, 24336, 26718), (8, 8, 5268, 50952, 55953), (16, 16, 8944, 87200, 95772)] -/
#guard_msgs in
#eval [1,2,3,4].map check

/-- info: some [0, 1, 2, 4, 5, 6] -/
#guard_msgs in
#eval ((attempt (fixedRoot 2) (selected (flags (n:=2) 3))).map fun ts =>
  (ts.map Prod.snd).mergeSort (· ≤ ·))

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Controls
