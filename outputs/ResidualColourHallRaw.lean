import ResidualColourHallNative
import ResidualColourDomainBarrier

namespace CanonicalResidual.ColourApexFold.ColourDomain.HallPeel.RawControl

open Cslib.Logic.PL

def input : CNF Nat := [[(0,false),(0,false)]]

private def original : Graph := OrientationFeedback.compile input

private abbrev terminals : Edge := (1,2)

private def colours : List (List (Nat × Fin 3)) := [
  [(0,1),(1,0),(2,1),(3,0),(4,2),(18,1),(83,2),(258,0),(627,0),(1298,2),(2403,0),(4098,1)],
  [(0,1),(1,0),(2,1),(3,0),(4,2),(18,2),(83,0),(258,0),(627,1),(1298,0),(2403,2),(4098,1)],
  [(0,1),(1,0),(2,1),(3,0),(4,2),(18,1),(83,0),(258,0),(627,2),(1298,0),(2403,2),(4098,1)]]

private def paint (c : Fin 3) (v : Nat) : Fin 3 := TileKeys.lookup 0 (colours.getD c.val []) v

private theorem proper (c : Fin 3) : Proper original (paint c) := by
  have check : ∀ d : Fin 3,original.2.all (fun e => paint d e.1 != paint d e.2) = true := by decide +kernel
  intro a _ b _ edge
  rcases adjacent_iff.mp edge with forward | reverse
  · exact bne_iff_ne.mp (List.all_eq_true.mp (check c) _ forward)
  · exact (bne_iff_ne.mp (List.all_eq_true.mp (check c) _ reverse)).symm

theorem raw_old_phase_undecided :
    ColourDomain.atPhase (original,initialise original) terminals false = none := by
  apply full_domain_remains_undecided (v := 627) (by decide +kernel)
  intro c
  have pinChecks : ∀ d : Fin 3,(paint d 1).val = 0 ∧ (paint d 2).val = 1 ∧ paint d 627 = d := by decide +kernel
  obtain ⟨first,second,atTarget⟩ := pinChecks c
  have all := (initialise_exact original (paint c)).mpr (proper c)
  have one := (pin_exact (g := original) (p := (1,0)) (by decide +kernel) (paint c)).mpr ⟨all,first⟩
  have two := (pin_exact (g := original) (p := (2,1)) (by decide +kernel) (paint c)).mpr ⟨one,second⟩
  exact ⟨paint c,two,atTarget⟩

private def core : Graph := peelGraph original

private def initial : State := (core,initialise core)

private def seededCore : State := (core,seeded (initialise core) terminals false)

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem raw_seed_peels_without_probes : shrink (core,forced seededCore) = (([],[]),[]) := by decide +kernel

theorem raw_new_phase_accepted : HallPeel.atPhase initial terminals false = some true := by
  change afterProbes (shrink (core,forced seededCore)) = some true
  rw [raw_seed_peels_without_probes]
  decide +kernel

private theorem hasPair : atPair initial terminals = some true := by
  have known := raw_new_phase_accepted
  cases first : HallPeel.atPhase initial terminals true with
  | none => simp [atPair,first,known,combine]
  | some answer => cases answer <;> simp [atPair,first,known,combine]

private theorem reaches_pair : solveGraph original ≠ none := by
  have listed : terminals ∈ TileScan.orderedCuts core :=
    TileScan.orderedCuts_complete (by decide +kernel) (by decide +kernel) (by decide)
  have scanned : scan initial ≠ none := by
    intro empty
    have reject := List.findSome?_eq_none_iff.mp empty terminals listed
    rw [hasPair] at reject
    contradiction
  intro noneFound
  change (afterProbes initial).orElse (fun _ => scan initial) = none at noneFound
  cases tried : afterProbes initial with
  | none => exact scanned (by simpa [tried] using noneFound)
  | some answer => simp [tried] at noneFound

theorem raw_graph_accepted : solveGraph original = some true := by
  cases found : solveGraph original with
  | none => exact (reaches_pair found).elim
  | some b => rw [(solve_graph_exact found).mpr ⟨paint 0,proper 0⟩]

theorem raw_entry_accepted (cap : Nat) : solveCNF cap input = some true := by
  have yes := raw_graph_accepted
  change (solveGraph original).orElse (fun _ => ColourDomain.portfolioCNF cap input) = some true
  simp [yes]

end CanonicalResidual.ColourApexFold.ColourDomain.HallPeel.RawControl
