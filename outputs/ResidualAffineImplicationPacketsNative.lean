import ResidualAffineImplicationPackets
import ResidualAffinePairClosurePacketsNative

namespace CanonicalResidual.PinSummary.ExteriorScope.AffineImplicationPackets

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Query Block)
open PhaseJoin
open AffineConditionedPackets (System Source)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation
  (Plan plan budget initial plan_poly budget_poly initial_poly advance advance_poly bitBudget board_bit_bound)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1950000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev K := encList N
private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev S := encPair G C
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev T := encList (encPair R R)
private abbrev OG := encOption G
private abbrev Result := encOption S
private abbrev Cut := encPair C K
private abbrev Verdict := encOption B
private abbrev Task := encPair encUnary C
private abbrev P := encPair K C
private abbrev Stage := encPair P G

theorem candidates_poly : ComputableInPolyTime candidates R C := by
  let single : ComputableInPolyTime (fun l : Literal Nat => [l]) L R := cons' id' (const [])
  let p := encPair R L
  let next := fst p L
  let pairs : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => p.1.map (fun m => [p.2,m])) p C :=
    mapWithInput (f := fun (p : Clause Nat × Literal Nat) m => [p.2,m])
      (fst R L) (cons' next.snd' (single.comp (snd p L)))
  let double := flatMapWithInput (f := fun (r : Clause Nat) l => r.map (fun m => [l,m])) id' pairs
  exact cons' (const ([] : Clause Nat)) (listAppend' (map single) double)

theorem short_frame_poly : ComputableInPolyTime shortFrame S C := by
  let q := encPair S R
  let p := fst q R
  let e := snd q R
  let query := p.fst'.fst'.prod (e.prod p.snd')
  let keep := filterWithInput (test := fun (p : Source × Clause Nat) c =>
    AffineDenialFusion.containsDenial (p.1.1,(c,p.2)))
    (candidates_poly.comp (snd S R)) (AffineDenialFusion.containsDenial_poly.comp query)
  exact flatMapWithInput (f := fun (s : Source) r => (candidates r).filter
    (fun c => AffineDenialFusion.containsDenial (s.1,(c,r)))) (snd G C) keep

theorem graph_poly : ComputableInPolyTime graph S G :=
  AffineRows.project_poly.comp ((AffineFrameConsequences.hull_poly.comp short_frame_poly).prod
    (const (encOut := K) []))

theorem feed_poly : ComputableInPolyTime (fun p : Plan × System => feed p.1 p.2) Stage G := by
  let board := snd P G
  let learned := graph_poly.comp (board.prod (fst P G).snd')
  exact listAppend' (AffineRelativeBasis.select_poly.comp (board.prod learned)) board

attribute [local irreducible] advance feed in
theorem step_poly : ComputableInPolyTime (fun p : Plan × System => step p.1 p.2) Stage G :=
  advance_poly.comp' (encMid := Stage) ((fst P G).prod feed_poly)

attribute [local irreducible] step initial plan budget in
theorem close_poly : ComputableInPolyTime close S G := by
  have names := (plan_poly.fst').polyBounded_length
  let vars := names.mul (((PolyBounded.const 2).mul names).add (.const 1))
  let row := ((PolyBounded.const 2).mul vars).add (.const 2)
  have cap : PolyBounded (fun s : Source => (S s).length)
      (fun s => bitBudget (K (plan s).1).length) :=
    (names.add (.const 1)).mul (((PolyBounded.const 2).mul row).add (.const 1))
  exact iterateWith (par := plan) (step := step) plan_poly budget_poly
    (initial_poly.comp (fst G C)) step_poly cap
    (fun s i _ => board_bit_bound (rounds_bounded s i))

theorem certify_poly : ComputableInPolyTime certify S OG := by
  let first := (optionSome G).comp (fst G C)
  let checked := AffinePairClosurePackets.check_poly
  let tested := checked.ite first (const none)
  exact checked.ite first (tested.comp (close_poly.prod (snd G C)))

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
    affine_poly AffinePairClosurePackets.report_poly ((optionSome S).comp value)
  exact choice.of_enc_eq (fun b => by cases h : affine b <;> simp [report,h])

theorem prepare_poly : ComputableInPolyTime prepare Cut Result :=
  AffinePairPackets.merge_poly.comp ((map report_poly).comp PrivatePivotBinaryInterface.blocks_poly)

theorem decide_cut_poly : ComputableInPolyTime decideCut Cut Verdict := by
  let choice := optionElimWithInput (body := fun (_ : Query) p => AffinePairPackets.finish p)
    prepare_poly (const none) (AffinePairPackets.finish_poly.comp (snd Cut S))
  exact choice.of_enc_eq (fun q => by cases h : prepare q <;> simp [decideCut,h])

theorem locate_poly : ComputableInPolyTime locate C Verdict :=
  findSome_poly CoveredPairClosure.candidates_poly decide_cut_poly

attribute [local irreducible] locate AffinePairClosurePackets.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  let choice := optionElimWithInput (body := fun (_ : Nat × CNF Nat) b => some b)
    (locate_poly.comp (snd encUnary C)) AffinePairClosurePackets.solve_with_poly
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

end CanonicalResidual.PinSummary.ExteriorScope.AffineImplicationPackets
