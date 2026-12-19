import ResidualHornSharedProductBranchReplay

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.BranchReplay

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open SharedClosure (Blocks encBlocks eligible)
open SharedJoinHardness (Frames encFrames summarize)
open ProductAnchors (Context)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (Pins read_poly)

set_option maxHeartbeats 2600000
set_option maxRecDepth 19000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev F := encFrames
private abbrev O := encOption B
private abbrev V := encBlocks
private abbrev X := encPair K (encPair (encList (encPair N N)) G)
private abbrev J := encPair X G
private abbrev Q := encPair J K

theorem sample_poly : ComputableInPolyTime (fun p : Names × Equations => sample p.1 p.2)
    (encPair K G) R :=
  (SharedAffine.recover_poly G SharedAffine.askAffine_poly).comp
    ((snd K G).prod ((map SharedQuadratic.single_poly).comp (fst K G)))

theorem projection_poly : ComputableInPolyTime (fun p : Pins × Nat => projection p.1 p.2)
    (encPair R N) B :=
  read_poly.comp ((fst R N).prod (SharedQuadratic.single_poly.comp (snd R N)))

private theorem hits_poly {S : Type} (encS : S ↪ List Bool) (check : S → Pins → Bool)
    (checker : ComputableInPolyTime (fun p : S × Pins => check p.1 p.2) (encPair encS R) B) (b : Bool) :
    ComputableInPolyTime (fun p : (S × Probe) × Nat => hits (check p.1.1) p.1.2 p.2 b)
      (encPair (encPair encS Q) N) B := by
  let input := encPair (encPair encS Q) N
  let p := fst (encPair encS Q) N
  let u := snd (encPair encS Q) N
  let rows := (ProductAnchors.branch_poly b).comp (p.snd'.fst'.prod u)
  let pick := sample_poly.comp (p.snd'.snd'.prod rows)
  have good := checker.comp (p.fst'.prod pick)
  exact (XORSAT.computableInPolyTime_solve.comp rows).ite good (const false (encIn := input))

theorem scan_poly {S : Type} (encS : S ↪ List Bool) (check : S → Pins → Bool)
    (checker : ComputableInPolyTime (fun p : S × Pins => check p.1 p.2) (encPair encS R) B) :
    ComputableInPolyTime (fun p : S × Probe => scan (check p.1) p.2) (encPair encS Q) B :=
  anyWithInput (test := fun (p : S × Probe) u => hits (check p.1) p.2 u false || hits (check p.1) p.2 u true)
    (snd encS Q).fst'.fst'.fst' (bool_or' (hits_poly encS check checker false) (hits_poly encS check checker true))

private theorem start_poly : ComputableInPolyTime (fun p : Frames × Names => start p.1 p.2) (encPair F K) Q := by
  let data := ProductAnchors.setup_poly.comp (fst F K)
  exact (data.fst'.fst'.prod data.snd').prod (snd F K)

private theorem frameCheck_poly : ComputableInPolyTime (fun p : Frames × Pins => frameCheck p.1 p.2) (encPair F R) B :=
  CNF.computableInPolyTime_eval (fst F R).fst'
    (projection_poly.comp ((fst (encPair F R) N).snd'.prod (snd (encPair F R) N)))

theorem frameHit_poly : ComputableInPolyTime frameHit F B :=
  (scan_poly F frameCheck frameCheck_poly).comp (id'.prod (start_poly.comp (id'.prod SharedQuadratic.coordinateNames_poly)))

theorem solve_poly : ComputableInPolyTime solve F O :=
  frameHit_poly.ite (const (some true)) ProductAnchors.solve_poly

private theorem blockCheck_poly : ComputableInPolyTime
    (fun p : (Blocks × Names) × Pins => blockCheck p.1.1 p.1.2 p.2) (encPair (encPair V K) R) B := by
  let encJob := encPair V K
  let input := encPair encJob R
  let data := fst input N
  let v := snd input N
  have item := v.prod (projection_poly.comp (data.snd'.prod v))
  have reads := mapWithInput
    (f := fun (p : (Blocks × Names) × Pins) v => (v,projection p.2 v)) (fst encJob R).snd' item
  exact (SharedClosure.each_poly 1).comp ((fst encJob R).fst'.prod reads)

theorem blockHit_poly : ComputableInPolyTime blockHit V B := by
  let src := id' (encIn := V)
  let ns := SharedClosure.shared_poly
  let selection := start_poly.comp (SharedJoinHardness.summarize_poly.prod ns)
  exact (scan_poly (encPair V K) (fun p => blockCheck p.1 p.2) blockCheck_poly).comp
    ((src.prod ns).prod selection)

theorem run_poly : ComputableInPolyTime run V O := by
  let guard := allWithInput (test := fun (_ : Blocks) b => eligible 1 b) (id' (encIn := V))
    ((SharedClosure.eligible_poly 1).comp (snd V (encPair G C)))
  exact (bool_and' guard blockHit_poly).ite (const (some true)) ProductAnchors.run_poly

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.BranchReplay
