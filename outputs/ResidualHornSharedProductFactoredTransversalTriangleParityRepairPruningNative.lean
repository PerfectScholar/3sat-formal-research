import ResidualHornSharedProductFactoredTransversalTriangleParityRepairPruning
import ResidualHornSharedProductFactoredTransversalTriangleParityDefectMatchingNative
import ResidualSplitPathSubsumptionNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineClauseVolume (Query encQuery)
open CanonicalResidual.SemanticSupport.SplitPath.Subsumption (clean_poly)

set_option maxRecDepth 15000
set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev M := encList V
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev G := encSystem
private abbrev Q := encQuery
private abbrev O := encOption B

theorem repair_signs_poly : ComputableInPolyTime repairSigns C B := by
  let l := snd C L
  let value := reference_poly.comp ((fst C L).prod l.fst')
  exact allWithInput (test := fun (f : CNF Nat) (l : Literal Nat) => referenceBit f l.1 == l.2)
    (flatten L) (beq value l.snd')

private theorem shared_repair_row_poly : ComputableInPolyTime
    (fun p : Clause Nat × List Nat => sharedRepairRow p.1 p.2) (encPair R V) B := by
  let X := encPair R V
  let Y := encPair X L
  let p := fst Y L
  let last := (snd Y L).fst'
  let other := bool_not.comp (beq p.snd'.fst' last)
  let included := contains p.fst'.snd' last
  have secondTest : ComputableInPolyTime (fun p : ((Clause Nat × List Nat) × Literal Nat) × Literal Nat =>
      p.1.2.1 != p.2.1 && p.1.1.2.contains p.2.1) (encPair Y L) B := bool_and' other included
  let second := anyWithInput (test := fun (p : (Clause Nat × List Nat) × Literal Nat) (t : Literal Nat) =>
    p.2.1 != t.1 && p.1.2.contains t.1) (fst X L).fst' secondTest
  let first := contains (fst X L).snd' (snd X L).fst'
  exact anyWithInput (test := fun (p : Clause Nat × List Nat) (l : Literal Nat) => p.2.contains l.1 &&
    p.1.any fun (t : Literal Nat) => l.1 != t.1 && p.2.contains t.1) (fst R V) (bool_and' first second)

theorem paid_by_repair_poly : ComputableInPolyTime
    (fun p : VariableMenus × Clause Nat => paidByRepair p.1 p.2) (encPair M R) B := by
  let X := encPair M R
  let allNames := (flatten N).comp (fst X L).fst'
  have outside : ComputableInPolyTime (fun p : (VariableMenus × Clause Nat) × Literal Nat =>
      !p.1.1.flatten.contains p.2.1) (encPair X L) B := bool_not.comp (contains allNames (snd X L).fst')
  let free := anyWithInput (test := fun (p : VariableMenus × Clause Nat) (l : Literal Nat) => !p.1.flatten.contains l.1)
    (snd M R) outside
  let twins := anyWithInput (test := fun (p : VariableMenus × Clause Nat) row => sharedRepairRow p.2 row)
    (fst M R) (shared_repair_row_poly.comp ((fst X V).snd'.prod (snd X V)))
  exact bool_or' free twins

theorem repair_core_poly : ComputableInPolyTime repairCore Q C := by
  let X := encPair M C
  let menus := defect_menus_poly.comp reflected_board_poly
  let keep := bool_not.comp (paid_by_repair_poly.comp ((fst X R).fst'.prod (snd X R)))
  let trim := filterWithInput (test := fun (p : VariableMenus × CNF Nat) r => !paidByRepair p.1 r)
    (snd M C) keep
  exact trim.comp (menus.prod (snd G C))

theorem trimmed_parity_query_poly : ComputableInPolyTime trimmedParityQuery Q Q :=
  (fst G C).prod (clean_poly.comp repair_core_poly)

theorem repair_ready_poly : ComputableInPolyTime repairReady Q B :=
  bool_and' CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.separate_poly
    (repair_signs_poly.comp (snd G C))

theorem solve_shared_parity_poly : ComputableInPolyTime solveSharedParity Q O :=
  repair_ready_poly.ite (solve_parity_defects_poly.comp trimmed_parity_query_poly) (const none)

def solveSharedParityCNF (f : CNF Nat) : Option Bool :=
  (solveSharedParity (paritySource f)).orElse fun _ => solveParityDefectsCNF f

theorem solve_shared_parity_cnf_exact {f : CNF Nat} {out : Bool}
    (hit : solveSharedParityCNF f = some out) : out = true ↔ f.Satisfiable := by
  cases trial : solveSharedParity (paritySource f) with
  | none => exact solve_parity_defects_cnf_exact (by simpa [solveSharedParityCNF,trial] using hit)
  | some v =>
    have eq : v = out := by simpa [solveSharedParityCNF,trial] using hit
    subst out
    exact (solve_shared_parity_exact trial).trans (parity_source_sat f)

attribute [local irreducible] solveSharedParity paritySource solveParityDefectsCNF in
theorem solve_shared_parity_cnf_poly : ComputableInPolyTime solveSharedParityCNF C O :=
  BinaryTorsoPath.Mixed.orElse_poly (solve_shared_parity_poly.comp parity_source_poly) solve_parity_defects_cnf_poly

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
