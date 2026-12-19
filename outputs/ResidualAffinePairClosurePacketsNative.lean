import ResidualAffinePairClosurePackets
import ResidualAffineConditionedPacketsNative

namespace CanonicalResidual.PinSummary.ExteriorScope.AffinePairClosurePackets

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Query Block)
open PhaseJoin
open AffineConditionedPackets (System Source)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation
  (close_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1350000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev S := encPair G C
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev T := encList (encPair R R)
private abbrev OG := encOption G
private abbrev Result := encOption S
private abbrev Cut := encPair C (encList encNat)
private abbrev Verdict := encOption B
private abbrev Task := encPair encUnary C

theorem check_poly : ComputableInPolyTime check S B := by
  let q := fst S R
  let r := snd S R
  exact allWithInput (test := fun (s : Source) r => AffineConditionedPackets.taut s.1 r) (snd G C)
    (AffineConditionedPackets.taut_poly.comp (q.fst'.prod r))

theorem certify_poly : ComputableInPolyTime certify S OG := by
  let first := (optionSome G).comp (fst G C)
  let tested := check_poly.ite first (const none)
  exact check_poly.ite first (tested.comp (close_poly.prod (snd G C)))

theorem affine_poly : ComputableInPolyTime affine T OG := by
  let f := PrivatePivotBinaryInterface.raw_poly
  let compiled := certify_poly.comp ((AffineCoordinatePackets.board_poly.comp f).prod f)
  let projected := AffineConditionedPackets.project_to_poly.comp
    ((BinaryComponentInterface.inside_poly.comp (fst T G)).prod (snd T G))
  exact optionMapWithInput (f := fun (b : Block) F =>
    AffineConditionedPackets.projectTo (BinaryComponentInterface.inside b) F) compiled projected

theorem report_poly : ComputableInPolyTime report T Result := by
  let value := (snd T G).prod (const (encOut := C) [])
  let choice := optionElimWithInput (body := fun (_ : Block) F => some (F,[]))
    affine_poly AffineConditionedPackets.report_poly ((optionSome S).comp value)
  exact choice.of_enc_eq (fun b => by cases h : affine b <;> simp [report,h])

theorem prepare_poly : ComputableInPolyTime prepare Cut Result :=
  AffinePairPackets.merge_poly.comp ((map report_poly).comp PrivatePivotBinaryInterface.blocks_poly)

theorem decide_cut_poly : ComputableInPolyTime decideCut Cut Verdict := by
  let choice := optionElimWithInput (body := fun (_ : Query) p => AffinePairPackets.finish p)
    prepare_poly (const none) (AffinePairPackets.finish_poly.comp (snd Cut S))
  exact choice.of_enc_eq (fun q => by cases h : prepare q <;> simp [decideCut,h])

theorem locate_poly : ComputableInPolyTime locate C Verdict :=
  findSome_poly CoveredPairClosure.candidates_poly decide_cut_poly

attribute [local irreducible] locate AffineConditionedPackets.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  let choice := optionElimWithInput (body := fun (_ : Nat × CNF Nat) b => some b)
    (locate_poly.comp (snd encUnary C)) AffineConditionedPackets.solve_with_poly
    ((optionSome B).comp (snd Task B))
  exact choice.of_enc_eq (fun p => by cases h : locate p.2 <;> simp [solveWith,Function.comp_apply,h])

attribute [local irreducible] solveWith CheckedBinaryInterface.budget in
theorem solve_poly : ComputableInPolyTime solve C Verdict := by
  let pack (f : CNF Nat) : Nat × CNF Nat := (CheckedBinaryInterface.budget f,f)
  have packed : ComputableInPolyTime pack C Task :=
    CheckedBinaryInterface.budget_poly.prod (id' (encIn := C))
  have machine : ComputableInPolyTime ((fun p : Nat × CNF Nat => solveWith p.1 p.2) ∘ pack) C Verdict :=
    ComputableInPolyTime.comp solve_with_poly packed
  exact machine.of_enc_eq (fun _ => rfl)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable := solve_with_exact hit

end CanonicalResidual.PinSummary.ExteriorScope.AffinePairClosurePackets
