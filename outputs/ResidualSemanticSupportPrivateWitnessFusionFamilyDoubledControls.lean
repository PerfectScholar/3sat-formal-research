import ResidualSemanticSupportPrivateWitnessFusionFamilyDoubledReach
import ResidualSemanticSupportPrivateWitnessFusionFamilyDoubledModel

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed.Doubled.Controls

open Cslib.Logic.PL

private def check (n : Nat) : Nat × Bool × Bool × Option Bool × Nat × Nat × Nat :=
  -- root_indexed gives this same tagging after all three preparatory passes.
  let f := input n
  let ts := initial (Join.fromCNF f)
  let masks := List.range (2^n)
  let paths := masks.map (fun m => DisjointOffers.select (job n) (fun i => m.testBit i.val))
  let keys := paths.map (fun ps => ((run ts ps).map Prod.snd).mergeSort (· ≤ ·))
  let peak := paths.foldl (fun size ps => (prefixes ts ps).foldl (fun k t => max k (bits t)) size) 0
  (f.length,PureSweep.sweep f == f,SinglePairPivot.reduce f == f,
    recognizeModel f,keys.dedup.length,peak,2*bits ts)

/--
info: [(40, true, true, some true, 2, 300427, 567520), (80, true, true, some true, 4, 1061574, 2005440),
  (120, true, true, some true, 8, 2283441, 4313760)]
-/
#guard_msgs in
#eval [1,2,3].map check

theorem distinct_names_same_residue :
    CNF.Satisfiable ([[(0,true)],[(5,false)]] : CNF Nat) ∧
      recognizeModel [[(0,true)],[(5,false)]] = none := by
  exact ⟨⟨fun v => v == 0,by decide +kernel⟩,by decide +kernel⟩

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed.Doubled.Controls
