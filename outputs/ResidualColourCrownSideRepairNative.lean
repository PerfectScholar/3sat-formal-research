import ResidualColourCrownSideRepair
import ResidualColourTwoPortDiscoveryNative
import ResidualProbeSharedSeedPairBipartiteNative

namespace CanonicalResidual.ColourApexFold.CrownSideRepair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TerminalPadding.PairBank.Choice
open TwoPortProjection.Discovery (component component_poly)
open CrownRecovery (minimum minimum_poly)
open CrownAdmission (tryShrink try_shrink_exact try_shrink_progress try_shrink_poly
  solveFixedGraph solve_fixed_graph_exact solve_fixed_graph_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (coloring_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open WideRelativeCompletion.PairCompatibility.ObservedColour (compactAttack compact_attack_exact compact_attack_poly)

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encPair V Es
private abbrev P := encPair G V
private abbrev Q := encPair P N
private abbrev O := encOption G

set_option maxHeartbeats 1000000

private theorem near_region_poly : ComputableInPolyTime
    (fun p : (Graph × List Nat) × Nat => p.1.2.any (adjacent p.1.1 p.2)) Q encBool := by
  let p := fst Q N
  let x := snd Q N
  exact anyWithInput (test := fun (q : (Graph × List Nat) × Nat) y => adjacent q.1.1 q.2 y)
    (fst P N).snd' (adjacent_poly.comp (p.fst'.fst'.prod (p.snd'.prod x)))

theorem boundary_poly : ComputableInPolyTime (fun p : Graph × List Nat => boundary p.1 p.2) P V := by
  let p := fst P N
  let x := snd P N
  exact filterWithInput (test := fun (q : Graph × List Nat) y => !q.2.contains y && q.2.any (adjacent q.1 y))
    (fst G V).fst' (bool_and' (bool_not.comp (contains p.snd' x)) near_region_poly)

theorem stems_poly : ComputableInPolyTime (fun p : Graph × List Nat => stems p.1 p.2) P V :=
  filterWithInput (test := fun (q : Graph × List Nat) y => (boundary q.1 q.2).any (adjacent q.1 y))
    ((AutarkyProfile.dedup_poly N).comp (snd G V))
    (near_region_poly.comp ((((fst G V).prod boundary_poly).comp (fst P N)).prod (snd P N)))

theorem interior_poly : ComputableInPolyTime (fun p : Graph × List Nat => interior p.1 p.2) P V :=
  filterWithInput (test := fun (q : Graph × List Nat) y => !(stems q.1 q.2).contains y)
    (snd G V) (bool_not.comp (contains (stems_poly.comp (fst P N)) (snd P N)))

theorem erase_poly : ComputableInPolyTime (fun p : Graph × List Nat => erase p.1 p.2) P G := by
  let p := fst P E
  let e := snd P E
  let keep := bool_not.comp (bool_and' (contains p.snd' e.fst') (contains p.snd' e.snd'))
  exact (fst G V).fst'.prod
    (filterWithInput (test := fun (q : Graph × List Nat) (a : Edge) => !(q.2.contains a.1 && q.2.contains a.2))
      (fst G V).snd' keep)

private theorem misses_poly : ComputableInPolyTime (fun p : (Graph × List Nat) × Nat =>
    misses p.1.1 p.1.2 p.2) Q V := by
  let p := fst Q N
  let y := snd Q N
  exact filterWithInput (test := fun (q : (Graph × List Nat) × Nat) z => !adjacent q.1.1 q.2 z)
    (fst P N).snd' (bool_not.comp (adjacent_poly.comp (p.fst'.fst'.prod (p.snd'.prod y))))

private theorem sparse_at_poly : ComputableInPolyTime (fun p : (Graph × List Nat) × Nat =>
    decide (3 * (misses p.1.1 p.1.2 p.2).length < p.1.2.length)) Q encBool :=
  binary_lt' (binary_mul' (const 3) (length_list_binary' misses_poly))
    (length_list_binary' (fst P N).snd')

private theorem independent_poly : ComputableInPolyTime (fun p : Graph × List Nat =>
    p.2.all fun u => p.2.all fun v => !adjacent p.1 u v) P encBool := by
  let p := fst Q N
  let y := snd Q N
  let pair := p.snd'.prod y
  let test := bool_not.comp (adjacent_poly.comp (p.fst'.fst'.prod pair))
  let inner := allWithInput (test := fun (q : (Graph × List Nat) × Nat) v => !adjacent q.1.1 q.2 v)
    (fst P N).snd' test
  exact allWithInput (test := fun (q : Graph × List Nat) u => q.2.all fun v => !adjacent q.1 u v)
    (snd G V) inner

attribute [local irreducible] boundary stems interior in
theorem valid_poly : ComputableInPolyTime (fun p : Graph × List Nat => valid p.1 p.2) P encBool := by
  let input := fst G V
  let point := fst P N
  let regionLive := allWithInput (test := fun (q : Graph × List Nat) u => q.1.1.contains u)
    (snd G V) (contains point.fst'.fst' (snd P N))
  let independent := independent_poly.comp (input.prod stems_poly)
  let subgraph := induce_poly.comp (input.prod interior_poly)
  let two := TwoSAT.computableInPolyTime_solve.comp (coloring_poly.comp subgraph.snd')
  let density := allWithInput
    (test := fun (q : Graph × List Nat) x => decide (3 * (misses q.1 (stems q.1 q.2) x).length < (stems q.1 q.2).length))
    boundary_poly (sparse_at_poly.comp (((input.prod stems_poly).comp point).prod (snd P N)))
  exact bool_and' (bool_and' (bool_and' regionLive independent) two) density

def leastRegion (g : Graph) (s : Nat) : List Nat := component (induce g (minimum g),s)

def offer (g : Graph) (r : List Nat) : Option Graph :=
  if valid g r then tryShrink (erase g (interior g r)) else none

def tryRepair (g : Graph) : Option Graph :=
  (minimum g).findSome? fun s => offer g (leastRegion g s)

theorem offer_exact {g out : Graph} {r : List Nat} (found : offer g r = some out) :
    Colourable out 3 ↔ Colourable g 3 := by
  by_cases ok : valid g r = true
  · rw [offer,ite_eq_left ok] at found
    exact (try_shrink_exact found).trans (erase_exact ok)
  · simp [offer,ok] at found

theorem try_repair_exact {g out : Graph} (found : tryRepair g = some out) :
    Colourable out 3 ↔ Colourable g 3 := by
  obtain ⟨_,_,hit⟩ := List.exists_of_findSome?_eq_some found
  exact offer_exact hit

theorem try_repair_progress {g out : Graph} (found : tryRepair g = some out) : out.1.length < g.1.length := by
  obtain ⟨s,_,hit⟩ := List.exists_of_findSome?_eq_some found
  by_cases ok : valid g (leastRegion g s) = true
  · rw [offer,ite_eq_left ok] at hit
    have less := try_shrink_progress hit
    exact less
  · simp [offer,ok] at hit

theorem try_repair_succeeds {g out : Graph} {s : Nat} (seed : s ∈ minimum g)
    (hit : offer g (leastRegion g s) = some out) : ∃ next,tryRepair g = some next := by
  cases test : tryRepair g with
  | some next => exact ⟨next,rfl⟩
  | none => rw [List.findSome?_eq_none_iff.mp test s seed] at hit; contradiction

theorem least_region_poly : ComputableInPolyTime (fun p : Graph × Nat => leastRegion p.1 p.2)
    (encPair G N) V :=
  component_poly.comp (((induce_poly.comp ((id' (encIn := G)).prod minimum_poly)).comp (fst G N)).prod (snd G N))

theorem offer_poly : ComputableInPolyTime (fun p : Graph × List Nat => offer p.1 p.2) P O :=
  valid_poly.ite (try_shrink_poly.comp (erase_poly.comp ((fst G V).prod interior_poly))) (const none)

attribute [local irreducible] offer leastRegion minimum ComputableInPolyTime encOption encPair encList in
theorem try_repair_poly : ComputableInPolyTime tryRepair G O := by
  change ComputableInPolyTime (fun g => (minimum g).findSome? (fun s => offer g (leastRegion g s))) G O
  have candidate : ComputableInPolyTime (fun p : Graph × Nat => offer p.1 (leastRegion p.1 p.2)) (encPair G N) O :=
    offer_poly.comp ((fst G N).prod least_region_poly)
  exact findSome_poly (offer := fun g s => offer g (leastRegion g s)) minimum_poly candidate

def solveRepairedGraph (g : Graph) : Option Bool :=
  (solveFixedGraph g).orElse fun _ => (tryRepair g).bind solveFixedGraph

theorem solve_repaired_graph_exact {g : Graph} {b : Bool} (hit : solveRepairedGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  cases prior : solveFixedGraph g with
  | some answer =>
    have eq : answer = b := by simpa [solveRepairedGraph,prior] using hit
    exact solve_fixed_graph_exact (eq ▸ prior)
  | none =>
    cases repaired : tryRepair g with
    | none => simp [solveRepairedGraph,prior,repaired] at hit
    | some next =>
      have solved : solveFixedGraph next = some b := by simpa [solveRepairedGraph,prior,repaired] using hit
      exact (solve_fixed_graph_exact solved).trans (try_repair_exact repaired)

theorem solve_repaired_graph_preserves {g : Graph} {b : Bool} (hit : solveFixedGraph g = some b) :
    solveRepairedGraph g = some b := by simp [solveRepairedGraph,hit]

theorem solve_repaired_graph_poly : ComputableInPolyTime solveRepairedGraph G (encOption encBool) := by
  let O := encOption encBool
  let resume := optionElimWithInput (body := fun (_ : Graph) next => solveFixedGraph next)
    try_repair_poly (const (encOut := O) none) (solve_fixed_graph_poly.comp (snd G G))
  exact (optionElimWithInput (body := fun (_ : Graph) b => some b) solve_fixed_graph_poly resume
    ((optionSome encBool).comp (snd G encBool))).of_enc_eq (fun g => by
      cases prior : solveFixedGraph g <;> cases repaired : tryRepair g <;> simp [solveRepairedGraph,prior,repaired,O])

def solveRepairedCNF (f : CNF Nat) : Option Bool := solveRepairedGraph (compactAttack f)

theorem solve_repaired_cnf_exact {f : CNF Nat} {b : Bool} (hit : solveRepairedCNF f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_repaired_graph_exact hit).trans (compact_attack_exact f)

theorem solve_repaired_cnf_preserves {f : CNF Nat} {b : Bool} (hit : CrownAdmission.solveFixedCNF f = some b) :
    solveRepairedCNF f = some b := solve_repaired_graph_preserves hit

theorem solve_repaired_cnf_poly : ComputableInPolyTime solveRepairedCNF encCNF (encOption encBool) :=
  solve_repaired_graph_poly.comp compact_attack_poly

end CanonicalResidual.ColourApexFold.CrownSideRepair
