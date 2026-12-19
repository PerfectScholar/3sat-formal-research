import ResidualAffineConditionedPackets
import ResidualAffineCoordinatePacketsNative
import ResidualAffineBoundaryCoverNative

namespace CanonicalResidual.PinSummary.ExteriorScope.AffineConditionedPackets

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open GuardComponents (Query Block)
open TwoNameComponentQuotient (Names)
open AffineAbsorption (State)
open AffineCoordinatePackets (Data)
open AffinePairPackets (Ends)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits
  (summarize_poly)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary
  (table)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Envelope
  (join_poly)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev E := encAffineEquation N
private abbrev P := encPair G R
private abbrev S := encPair G C
private abbrev D := encPair S K
private abbrev EndsEnc := encPair N N
private abbrev BG := encPair B B
private abbrev T := encList (encPair R R)
private abbrev GS := encList G
private abbrev O := encOption G
private abbrev OS := encList O
private abbrev Verdict := encOption B
private abbrev Result := encOption S
private abbrev Cut := encPair C K

theorem taut_poly : ComputableInPolyTime (fun p : System × Clause Nat => taut p.1 p.2) P B :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp
    (listAppend' (AffineClauseVolume.deny_poly.comp (snd G R)) (fst G R)))

theorem row_poly : ComputableInPolyTime (fun p : System × Clause Nat => row p.1 p.2) P O := by
  let pick : ComputableInPolyTime (fun rs : System => if rs.isEmpty then none else some rs) G O :=
    ((decide_eq' (length_list E) (const 0)).ite (const none) (optionSome G)).of_enc_eq
      (fun rs => by cases rs <;> rfl)
  exact taut_poly.ite (const (some [])) (pick.comp summarize_poly)

private theorem all_some_poly :
    ComputableInPolyTime (fun rs : List (Option System) => rs.all Option.isSome) OS B :=
  allWithInput (test := fun (_ : List (Option System)) x => x.isSome) id'
    (optionIsSome (snd OS O))

theorem unwrap_poly : ComputableInPolyTime unwrap OS GS :=
  map (optionGetDWithInput (id' (encIn := O)) (const ([] : System)))

theorem compile_poly : ComputableInPolyTime compile S O := by
  let c := fst S R
  let options := mapWithInput (f := fun (p : Source) r => row p.1 r) (snd G C)
    (row_poly.comp (c.fst'.prod (snd S R)))
  let addRows := listAppend' ((flatten E).comp (unwrap_poly.comp options)) (fst G C)
  exact (all_some_poly.comp options).ite ((optionSome G).comp addRows) (const none)

private abbrev Scan := encPair G GS

theorem scan_poly (n : Nat) :
    ComputableInPolyTime (fun p : System × Families => scan n p.1 p.2) Scan B := by
  induction n with
  | zero => exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp (fst G GS))
  | succ n ih =>
    let c := fst Scan E
    let e := snd Scan E
    let tail := (tail (encA := G)).comp c.snd'
    let step := (cons' (AffineWidthTwo.negate_poly.comp e) c.fst').prod tail
    exact allWithInput (test := fun (p : System × Families) e =>
      scan n (AffineWidthTwo.negate e :: p.1) p.2.tail)
      ((headD (encA := G) (encL := GS) ([] : System)).comp (snd G GS)) (ih.comp step)

theorem merge_poly : ComputableInPolyTime
    PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.merge
    GS G :=
  join_poly.comp (show ComputableInPolyTime table GS (encList (encPair G encIntBin)) from
    map ((id' (encIn := G)).prod (const (1 : Int) (encOut := encIntBin))))

theorem consolidate_poly : ComputableInPolyTime consolidate OS O := by
  let hull := merge_poly.comp unwrap_poly
  let pass := (scan_poly 4).comp (hull.prod unwrap_poly)
  exact all_some_poly.ite (pass.ite ((optionSome G).comp hull) (const none)) (const none)

theorem hidden_poly :
    ComputableInPolyTime (fun p : Names × System => hidden p.1 p.2) (encPair K G) K := by
  let input := encPair K G
  exact filterWithInput (test := fun (p : Names × System) v => !p.1.contains v)
    (AffineRows.labels_poly.comp (snd K G))
    (bool_not.comp (contains (fst input N).fst' (snd input N)))

theorem project_to_poly :
    ComputableInPolyTime (fun p : Names × System => projectTo p.1 p.2) (encPair K G) G :=
  AffineRows.project_poly.comp ((snd K G).prod hidden_poly)

private abbrev PinInput := encPair (encPair G EndsEnc) BG

theorem conditioned_poly :
    ComputableInPolyTime (fun p : (System × Ends) × Bits => conditioned p.1.1 p.1.2 p.2) PinInput G := by
  let links := (fst (encPair G EndsEnc) BG).snd'
  let bs := snd (encPair G EndsEnc) BG
  let x := AffineClauseLearning.pin_poly.comp (links.fst'.prod bs.fst')
  let y := AffineClauseLearning.pin_poly.comp (links.snd'.prod bs.snd')
  exact cons' x (cons' y (fst (encPair G EndsEnc) BG).fst')

private abbrev Plan := encPair D EndsEnc
private abbrev Branch := encPair Plan BG

theorem branch_poly :
    ComputableInPolyTime (fun p : (Data × Ends) × Bits => branch p.1.1 p.1.2 p.2) Branch O := by
  let d := fst Plan BG
  let base := d.fst'.fst'
  let board := conditioned_poly.comp ((base.fst'.prod d.snd').prod (snd Plan BG))
  let compiled := compile_poly.comp (board.prod base.snd')
  let projected := project_to_poly.comp
    ((fst Branch G).fst'.fst'.snd'.prod (snd Branch G))
  exact optionMapWithInput (f := fun (p : (Data × Ends) × Bits) G => projectTo p.1.1.2 G)
    compiled projected

theorem branches_poly :
    ComputableInPolyTime (fun p : Data × Ends => branches p.1 p.2) Plan OS :=
  mapWithInput (f := fun (p : Data × Ends) x => branch p.1 p.2 x) (const (encOut := encList BG) bits) branch_poly

theorem offer_poly : ComputableInPolyTime (fun p : Data × Ends => offer p.1 p.2) Plan O :=
  consolidate_poly.comp branches_poly

theorem affine_poly : ComputableInPolyTime affine T O := by
  let f := PrivatePivotBinaryInterface.raw_poly
  let d := ((AffineCoordinatePackets.board_poly.comp f).prod f).prod BinaryComponentInterface.inside_poly
  exact (findSome_poly AffineCoordinatePackets.all_pairs_poly offer_poly).comp d

theorem report_poly : ComputableInPolyTime report T Result := by
  let made := (snd T G).prod (const (encOut := C) [])
  let result := optionElimWithInput (body := fun (_ : Block) F => some (F,[])) affine_poly
    AffineCoordinatePackets.report_poly ((optionSome S).comp made)
  exact result.of_enc_eq (fun b => by cases h : affine b <;> simp [report,h])

theorem prepare_poly : ComputableInPolyTime prepare Cut Result :=
  AffinePairPackets.merge_poly.comp ((map report_poly).comp PrivatePivotBinaryInterface.blocks_poly)

theorem decide_cut_poly : ComputableInPolyTime decideCut Cut Verdict := by
  let result := optionElimWithInput (body := fun (_ : Query) p => AffinePairPackets.finish p)
    prepare_poly (const none) (AffinePairPackets.finish_poly.comp (snd Cut S))
  exact result.of_enc_eq (fun q => by cases h : prepare q <;> simp [decideCut,h])

theorem locate_poly : ComputableInPolyTime locate C Verdict :=
  findSome_poly CoveredPairClosure.candidates_poly decide_cut_poly

private abbrev Task := encPair U C

attribute [local irreducible] locate AffineCoordinatePackets.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  let result := optionElimWithInput (body := fun (_ : Nat × CNF Nat) b => some b)
    (locate_poly.comp (snd U C)) AffineCoordinatePackets.solve_with_poly ((optionSome B).comp (snd Task B))
  exact result.of_enc_eq (fun p => by cases h : locate p.2 <;> simp [solveWith,Function.comp_apply,h])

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

end CanonicalResidual.PinSummary.ExteriorScope.AffineConditionedPackets
