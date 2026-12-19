import ResidualSeedAutarkyCompactBoundaryTablesQuartetParitySolve
import ResidualSeedAutarkyCompactBoundaryTablesParityChainNative

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.QuartetParity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open CanonicalResidual.PhaseJoin
open AffineSharedElimination.Update (encStage)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ls := encList Ns
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev E := encAffineEquation N
private abbrev T := encPair Ns (encList (encPair Ns N))
private abbrev Ts := encList T
private abbrev G := XORSAT.encoding
private abbrev S := encPair G C
private abbrev Out := encOption B

set_option maxRecDepth 24000
set_option maxHeartbeats 5500000
attribute [local irreducible] learn solveWith ParityChain.decideLive

private theorem labels_poly : ComputableInPolyTime labels R Ns :=
  (AutarkyProfile.dedup_poly N).comp (map (fst N B))

private theorem union_poly : ComputableInPolyTime (fun p : Names × Names => union p.1 p.2)
    (encPair Ns Ns) Ns := by
  let sources := listAppend N
  let distinct := (AutarkyProfile.dedup_poly N).comp sources
  let args := encPair Ns N
  let sorted := insertionSortWithInput (r := fun (_ : Names) u v => u ≤ v) (id' (encIn := Ns))
    (binary_le' (fst args N).snd' (snd args N))
  exact sorted.comp distinct

private theorem scopes_poly : ComputableInPolyTime scopes C Ls := by
  let domains := (AutarkyProfile.dedup_poly Ns).comp (map labels_poly)
  let input := encPair Ls Ns
  let pairs := (fst input Ns).snd'.prod (snd input Ns)
  let inner := mapWithInput (f := fun (p : List Names × Names) v => union p.2 v)
    (fst Ls Ns) (union_poly.comp pairs)
  let allPairs := flatMapWithInput (f := fun (ys : List Names) u => ys.map (union u))
    (id' (encIn := Ls)) inner
  let bound := beq (length_list N) (const 4)
  exact (((AutarkyProfile.dedup_poly Ns).comp (filter bound)).comp allPairs).comp domains

private theorem enclosed_poly : ComputableInPolyTime (fun p : CNF Nat × Names => enclosed p.1 p.2)
    (encPair C Ns) C := by
  let root := encPair C Ns
  let row := encPair root R
  let inScope := contains (fst row L).fst'.snd' (snd row L).fst'
  let every := allWithInput (test := fun (p : (CNF Nat × Names) × Clause Nat) l => p.1.2.contains l.1)
    (snd root R) inScope
  exact filterWithInput (test := fun (p : CNF Nat × Names) r => r.all (fun l => p.2.contains l.1))
    (fst C Ns) every

private theorem words_poly : ComputableInPolyTime (fun p : CNF Nat × Names => words p.1 p.2)
    (encPair C Ns) Ls := by
  let root := encPair C Ns
  let word := encPair root Ns
  let a := contains (fst word N).snd' (snd word N)
  let check := CNF.computableInPolyTime_eval (σ := fun (p : (CNF Nat × Names) × Names) v => p.2.contains v)
    (enclosed_poly.comp (fst root Ns)) a
  let samples := (Pendant.alternatives_poly 4).comp (snd C Ns)
  exact filterWithInput (test := fun (p : CNF Nat × Names) key => (enclosed p.1 p.2).eval key.contains)
    samples check

private theorem parity_poly : ComputableInPolyTime (fun p : Names × Names => parity p.1 p.2)
    (encPair Ns Ns) B := by
  let root := encPair Ns Ns
  let bits := mapToBitsWithInput (f := fun (p : Names × Names) v => p.2.contains v)
    (fst Ns Ns) (contains (fst root N).snd' (snd root N))
  exact XORSAT.computableInPolyTime_sum.comp bits

private theorem fits_poly : ComputableInPolyTime (fun p : (Names × List Names) × Bool => fits p.1.1 p.1.2 p.2)
    (encPair (encPair Ns Ls) B) B := by
  let context := encPair Ns Ls
  let query := encPair context B
  let get := fst query Ns
  let test := parity_poly.comp (get.fst'.fst'.prod (snd query Ns))
  exact allWithInput (test := fun (p : (Names × List Names) × Bool) key => parity p.1.1 key == p.2)
    (fst context B).snd' (beq test get.snd')

private theorem localRows_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => localRows p.1 p.2) (encPair C Ns) G := by
  let root := encPair C Ns
  let query := fst root B
  let data := query.snd'.prod (words_poly.comp query)
  let test := fits_poly.comp (data.prod (snd root B))
  let found := filterWithInput (test := fun (p : CNF Nat × Names) b => fits p.2 (words p.1 p.2) b)
    (const (encOut := encList B) [false,true]) test
  let row := encAffineEquation_mk_polyTime N query.snd' (snd root B)
  exact mapWithInput (f := fun (p : CNF Nat × Names) b => equation p.2 b) found row

theorem learn_poly : ComputableInPolyTime learn C G := by
  unfold learn
  exact flatMapWithInput (f := localRows) scopes_poly localRows_poly

theorem solveWithExit_poly {exit : Exit}
    (use : ComputableInPolyTime (fun p : CoverEliminate.AffineFrame.Tape × AffineAbsorption.State =>
      exit p.1 p.2) (encPair encStage S) Out) :
    ComputableInPolyTime (fun p : XORSAT.System × CoverEliminate.Network =>
      solveWithExit exit p.1 p.2) (encPair G Ts) Out := by
  let input := encPair G Ts
  let combined := listAppend' (fst G Ts)
    (CoverEliminate.AffineFrame.frame_poly.comp (snd G Ts))
  let setup := combined.prod (snd G Ts)
  let tape := CoverEliminate.AffineFrame.prepareFrame_poly.comp (fst G Ts)
  let ready := (id' (encIn := input)).prod tape
  let check := AffineSharedElimination.Update.accepts_poly.comp ((snd input encStage).prod (const (encOut := G) []))
  let corrected := CoverEliminate.Clauses.decode_poly.comp
    (CoverEliminate.AffineFrame.withTape_poly.comp ((snd input encStage).prod (fst input encStage).snd'))
  let state := (fst input encStage).fst'.prod corrected
  let result := use.comp ((snd input encStage).prod state)
  unfold solveWithExit
  exact ((check.ite result (const (encOut := Out) (some false))).comp ready).comp setup

private theorem parityChainExit_poly :
    ComputableInPolyTime (fun p : CoverEliminate.AffineFrame.Tape × AffineAbsorption.State =>
      ParityChain.decideLive p.2) (encPair encStage S) Out :=
  ParityChain.decideLive_poly.comp (snd encStage S)

theorem solveWith_poly : ComputableInPolyTime (fun p : XORSAT.System × CoverEliminate.Network =>
    solveWith p.1 p.2) (encPair G Ts) Out := by
  unfold solveWith
  exact solveWithExit_poly (exit := fun _ => ParityChain.decideLive) parityChainExit_poly

theorem solveUsing_poly {exit : Exit}
    (use : ComputableInPolyTime (fun p : CoverEliminate.AffineFrame.Tape × AffineAbsorption.State =>
      exit p.1 p.2) (encPair encStage S) Out) : ComputableInPolyTime (solveUsing exit) S Out := by
  let width := (computableInPolyTime_all_length_le 3).comp (snd G C)
  let setup := (id' (encIn := S)).prod (learn_poly.comp (snd G C))
  let first := fst S G
  let learned := snd S G
  let blank := (listIsEmpty' E).comp learned
  let joined := listAppend' first.fst' learned
  let pack := Closure.pack_poly.comp first.snd'
  let next := (solveWithExit_poly use).comp (joined.prod pack)
  exact width.ite ((blank.ite (const (encOut := Out) none) next).comp setup) (const none)

theorem solve_poly : ComputableInPolyTime solve S Out := solveUsing_poly parityChainExit_poly

theorem sat_poly : ComputableInPolyTime sat C Out :=
  solve_poly.comp ((const (encOut := G) []).prod (id' (encIn := C)))

#print axioms learn_poly
#print axioms solveWithExit_poly
#print axioms solveUsing_poly
#print axioms solveWith_poly
#print axioms solve_poly
#print axioms sat_poly

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.QuartetParity
