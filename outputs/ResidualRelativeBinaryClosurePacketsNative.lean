import ResidualRelativeBinaryClosurePackets
import ResidualAffineImplicationPacketsNative

namespace CanonicalResidual.PinSummary.ExteriorScope.RelativeBinaryClosurePackets

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Query Block)
open PhaseJoin
open AffineConditionedPackets (System Source)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover
  (pairs_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev K := encList N
private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev S := encPair G C
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev PairEnc := encPair R R
private abbrev Pairs := encList PairEnc
private abbrev T := encList PairEnc
private abbrev OG := encOption G
private abbrev Result := encOption S
private abbrev Cut := encPair C K
private abbrev Verdict := encOption B
private abbrev Task := encPair encUnary C
private abbrev P := encPair S C
private abbrev Stage := encPair P C

theorem pool_poly : ComputableInPolyTime pool S C :=
  GuardPrivate.catalog_poly.comp
    (CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.plan_poly.fst')

theorem plan_poly : ComputableInPolyTime plan S P := id'.prod pool_poly

private abbrev Follows := encPair (encPair G PairEnc) R

theorem follows_poly :
    ComputableInPolyTime (fun p : (System × ClausePair) × Clause Nat => follows p.1.1 p.1.2 p.2) Follows B := by
  let ctx := fst (encPair G PairEnc) R
  let rows := snd (encPair G PairEnc) R
  let board := listAppend' (AffineClauseVolume.deny_poly.comp rows) ctx.fst'
  exact bool_not.comp (AffineClauseLearning.compatible_poly.comp (board.prod ctx.snd'))

private abbrev QueryEnc := encPair (encPair G Pairs) R

theorem proposes_poly :
    ComputableInPolyTime
      (fun p : (System × List ClausePair) × Clause Nat => proposes p.1.1 p.1.2 p.2) QueryEnc B := by
  let ctx := fst (encPair G Pairs) R
  let row := snd (encPair G Pairs) R
  let openPair := fst QueryEnc PairEnc
  let candidate := snd QueryEnc PairEnc
  let boardOnly := AffineConditionedPackets.taut_poly.comp (ctx.fst'.prod row)
  let test := follows_poly.comp
    ((openPair.fst'.fst'.prod candidate).prod openPair.snd')
  exact bool_or' boardOnly
    (anyWithInput (test := fun (p : (System × List ClausePair) × Clause Nat) pair =>
      follows p.1.1 pair p.2) ctx.snd' test)

attribute [local irreducible] proposes in
theorem step_poly : ComputableInPolyTime (fun p : Plan × CNF Nat => step p.1 p.2) Stage C := by
  let plan := fst P C
  let original := plan.fst'
  let prior := snd P C
  let available := pairs_poly.comp (listAppend' original.snd' prior)
  let data := (original.fst'.prod available).prod (prior.prod plan.snd')
  let packed := encPair (encPair G Pairs) (encPair C C)
  let outer := fst packed R
  let row := snd packed R
  let learn := proposes_poly.comp (outer.fst'.prod row)
  let already := contains outer.snd'.fst' row
  let keep := filterWithInput (test := fun (q : (System × List ClausePair) × (CNF Nat × CNF Nat)) c =>
    q.2.1.contains c || proposes q.1.1 q.1.2 c)
    (snd (encPair G Pairs) (encPair C C)).snd' (bool_or' already learn)
  exact keep.comp data

attribute [local irreducible] pool plan step in
theorem close_poly : ComputableInPolyTime close S C :=
  iterateWith (par := plan) (step := step) plan_poly ((length_list R).comp pool_poly) (const ([] : CNF Nat))
    step_poly pool_poly.polyBounded_length
    (fun s i _ => length_encList_sublist R (rounds_sublist s i))

theorem enrich_poly : ComputableInPolyTime enrich S S :=
  (fst G C).prod (listAppend' (snd G C) close_poly)

theorem certify_poly : ComputableInPolyTime certify S OG :=
  AffineImplicationPackets.certify_poly.comp enrich_poly

theorem affine_poly : ComputableInPolyTime affine T OG := by
  let f := PrivatePivotBinaryInterface.raw_poly
  let compiled := certify_poly.comp ((AffineCoordinatePackets.board_poly.comp f).prod f)
  let projected := AffineConditionedPackets.project_to_poly.comp
    ((BinaryComponentInterface.inside_poly.comp (fst T G)).prod (snd T G))
  exact optionMapWithInput (f := fun (b : Block) F =>
    AffineConditionedPackets.projectTo (BinaryComponentInterface.inside b) F) compiled projected

theorem report_poly : ComputableInPolyTime report T Result := by
  let value := (snd T G).prod (const (encOut := C) [])
  let choice := optionElimWithInput (body := fun (_ : Block) F => some (F,[])) affine_poly
    AffineImplicationPackets.report_poly ((optionSome S).comp value)
  exact choice.of_enc_eq (fun b => by cases h : affine b <;> simp [report,h])

theorem prepare_poly : ComputableInPolyTime prepare Cut Result :=
  AffinePairPackets.merge_poly.comp ((map report_poly).comp PrivatePivotBinaryInterface.blocks_poly)

theorem decide_cut_poly : ComputableInPolyTime decideCut Cut Verdict := by
  let choice := optionElimWithInput (body := fun (_ : Query) p => AffinePairPackets.finish p)
    prepare_poly (const none) (AffinePairPackets.finish_poly.comp (snd Cut S))
  exact choice.of_enc_eq (fun q => by cases h : prepare q <;> simp [decideCut,h])

theorem locate_poly : ComputableInPolyTime locate C Verdict :=
  findSome_poly CoveredPairClosure.candidates_poly decide_cut_poly

attribute [local irreducible] locate AffineImplicationPackets.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  let choice := optionElimWithInput (body := fun (_ : Nat × CNF Nat) b => some b)
    (locate_poly.comp (snd encUnary C)) AffineImplicationPackets.solve_with_poly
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

end CanonicalResidual.PinSummary.ExteriorScope.RelativeBinaryClosurePackets
