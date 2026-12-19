import ResidualWideRelativeHellyElimination
import ResidualWideRelativePairCompatibilityNative

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.Helly

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CompatibilityClosure (Domain Domains)
open Entry.Exterior (Batch)
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared
  renaming check -> checkPins

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev D := encList R
private abbrev Ds := encList D
private abbrev V := encPair N D
private abbrev Vs := encList V
private abbrev E := encPair N R
private abbrev Es := encList E
private abbrev P := encPair E E
private abbrev Ps := encList P
private abbrev S := encPair Vs Ps
private abbrev OS := encOption S
private abbrev Answer := encOption B
private abbrev I := encOracle
private abbrev Q := encPair I Ds
private abbrev C := encCNF
private abbrev Rep := encPair Ns (encPair D D)
private abbrev BatchEnc := encPair C (encList Rep)

set_option maxHeartbeats 2400000

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem scan_poly {σ α β : Type} {K : σ ↪ List Bool} {A : α ↪ List Bool} {F : β ↪ List Bool}
    {test : σ → α → β → Bool}
    (testTime : ComputableInPolyTime (fun q : σ × α × β => test q.1 q.2.1 q.2.2)
      (encPair K (encPair A F)) B) :
    ComputableInPolyTime (fun q : σ × List α × List β => scan q.2.1 q.2.2 (test q.1))
      (encPair K (encPair (encList A) (encList F))) B := by
  let X0 := encPair K (encPair (encList A) (encList F))
  let X1 := encPair X0 A
  let X2 := encPair X1 A
  let X3 := encPair X2 A
  let X4 := encPair X3 A
  let Y0 := σ × List α × List β
  let Y1 := Y0 × α
  let Y2 := Y1 × α
  let Y3 := Y2 × α
  let Y4 := Y3 × α
  let info := fst X4 F
  let ctx := info.fst'.fst'.fst'.fst'.fst'
  let seedX := info.fst'.fst'.fst'.snd'
  let seedY := info.fst'.fst'.snd'
  let seedZ := info.fst'.snd'
  let witness := info.snd'
  let edge := snd X4 F
  let check {read : _} (a : ComputableInPolyTime read (encPair X4 F) A) :=
    testTime.comp (ctx.prod (a.prod edge))
  let hasX := check seedX
  let hasY := check seedY
  let hasZ := check seedZ
  let hasW := check witness
  let two := bool_or' (bool_or' (bool_and' hasX hasY) (bool_and' hasX hasZ)) (bool_and' hasY hasZ)
  let accepts := bool_or' (bool_not.comp two) hasW
  let family := (fst X3 A).fst'.fst'.fst'.snd'.snd'
  let ground3 := (fst X2 A).fst'.fst'.snd'.fst'
  let ground2 := (fst X1 A).fst'.snd'.fst'
  let ground1 := (fst X0 A).snd'.fst'
  let ground0 := (snd K (encPair (encList A) (encList F))).fst'
  let common := allWithInput (test := fun (q : Y4) f =>
    !(twoOfSupport (test q.1.1.1.1.1) q.1.1.1.2 q.1.1.2 q.1.2 f) || test q.1.1.1.1.1 q.2 f)
    family accepts
  let chooseW := anyWithInput (test := fun (q : Y3) w => q.1.1.1.2.2.all fun f =>
    !(twoOfSupport (test q.1.1.1.1) q.1.1.2 q.1.2 q.2 f) || test q.1.1.1.1 w f)
    ground3 common
  let allZ := allWithInput (test := fun (q : Y2) z => q.1.1.2.1.any fun w => q.1.1.2.2.all fun f =>
    !(twoOfSupport (test q.1.1.1) q.1.2 q.2 z f) || test q.1.1.1 w f) ground2 chooseW
  let allY := allWithInput (test := fun (q : Y1) y => q.1.2.1.all fun z =>
    q.1.2.1.any fun w => q.1.2.2.all fun f =>
      !(twoOfSupport (test q.1.1) q.2 y z f) || test q.1.1 w f) ground1 allZ
  exact allWithInput (test := fun (q : Y0) x => q.2.1.all fun y => q.2.1.all fun z =>
    q.2.1.any fun w => q.2.2.all fun f =>
      !(twoOfSupport (test q.1) x y z f) || test q.1 w f) ground0 allY

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem support_family_poly : ComputableInPolyTime (fun q : Board × Vertex => supportFamily q.1 q.2)
    (encPair S V) Es := by
  let input := fst (encPair S V) E
  let e := snd (encPair S V) E
  let ok := allowed_poly.comp (input.fst'.prod (e.prod e))
  exact filterWithInput (test := fun (q : Board × Vertex) e => allowed q.1 e e)
    (endpoints_poly.comp neighbors_poly) ok

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem recognizable_poly : ComputableInPolyTime (fun q : Board × Vertex => recognizable q.1 q.2)
    (encPair S V) B := by
  let X := encPair S V
  let arg := fst X (encPair R E)
  let term := snd X (encPair R E)
  have check : ComputableInPolyTime (fun q : (Board × Vertex) × Clause Nat × Endpoint =>
      supports q.1.1 q.1.2 q.2.1 q.2.2) (encPair X (encPair R E)) B :=
    allowed_poly.comp (arg.fst'.prod ((arg.snd'.fst'.prod term.fst').prod term.snd'))
  exact (scan_poly (test := fun q => supports q.1 q.2) check).comp
    (id'.prod (live_rows_poly.prod support_family_poly))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem retire_poly : ComputableInPolyTime (fun q : Board × Vertex => retire q.1 q.2)
    (encPair S V) S := by
  let X := encPair S V
  let Y := encPair X Ns
  let near := (map (fst N D)).comp neighbors_poly
  let src := fst Y P
  let pq := snd Y P
  let hasBoth := bool_and' (contains src.snd' pq.fst'.fst') (contains src.snd' pq.snd'.fst')
  let actual := through_poly.comp (src.fst'.prod (src.snd'.prod pq))
  have keep : ComputableInPolyTime (fun q : (Board × Vertex) × List Nat × Pair =>
      keepPair q.1.1 q.1.2 q.2.1 q.2.2) (encPair X (encPair Ns P)) B :=
    (hasBoth.ite actual (const (encOut := B) true)).comp
      (((fst X (encPair Ns P)).prod (snd X (encPair Ns P)).fst').prod (snd X (encPair Ns P)).snd')
  let pairs := filterWithInput (test := fun (q : (Board × Vertex) × List Nat) (pq : Pair) =>
    keepPair q.1.1 q.1.2 q.2 pq) (fst X Ns).fst'.snd'
    (keep.comp (src.fst'.prod (src.snd'.prod pq)))
  exact others_poly.prod (pairs.comp (id'.prod near))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem step_poly : ComputableInPolyTime step S OS := by
  have find : ComputableInPolyTime (fun s => s.1.find? (candidate s)) S (encOption V) :=
    findWithInput (test := fun (s : Board) v => candidate s v) (fst Vs Ps)
      (bool_or' eligible_poly recognizable_poly)
  have proj : ComputableInPolyTime (fun q : Board × Vertex => project q.1 q.2) (encPair S V) S :=
    eligible_poly.ite PairCompatibility.retire_poly retire_poly
  let next := optionMapWithInput (f := fun (s : Board) v => project s v) find proj
  exact dead_poly.ite (const (encOut := OS) none) next

theorem close_poly : ComputableInPolyTime close S S := closeWith_poly step_poly step_sublist

theorem from_board_poly : ComputableInPolyTime fromBoard S Answer :=
  (BinaryTorsoPath.Mixed.orElse_poly inspect_poly (inspect_poly.comp close_poly)).comp
    PairCompatibility.close_poly

theorem decide_domains_poly : ComputableInPolyTime (fun q : Oracle × Domains => decideDomains q.1 q.2)
    Q Answer := by
  let active := ReportElimination.check_poly.comp ((fst I Ds).prod (const (encOut := R) []))
  exact active.ite (from_board_poly.comp prepare_poly) (const (encOut := Answer) (some false))

theorem decide_poly : ComputableInPolyTime decide BatchEnc Answer := by
  let positives := (map (snd Ns (encPair D D)).snd').comp (snd C (encList Rep))
  let setup := (build_poly.comp (fst C (encList Rep))).prod positives
  let closed := (fst I Ds).prod CompatibilityClosure.close_poly
  let evaluate := BinaryTorsoPath.Mixed.orElse_poly CompatibilityClosure.inspect_poly decide_domains_poly
  exact evaluate.comp (closed.comp setup)

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.Helly
