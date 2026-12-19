import ResidualSeedAutarkyCompactBoundaryTablesAffine
import ResidualSeedAutarkyCompactBoundaryTablesClosureNative
import ResidualProbeSharedSeedPairCoverEliminateAffineCorrectionNative

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Affine

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open AffineSharedElimination.Update (encStage)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev C := encCNF
private abbrev T := encPair Ns (encPair Ns (encList (encPair Ns (encPair B Ns))))
private abbrev Ts := encList T
private abbrev F := encPair Ns (encList (encPair Ns N))
private abbrev Net := encList F
private abbrev G := XORSAT.encoding
private abbrev S := encPair G C
private abbrev Out := encOption B

set_option maxRecDepth 22000
set_option maxHeartbeats 4400000
attribute [local irreducible] ComputableInPolyTime table Polarity.build Gauge.finish
attribute [local irreducible] CoverEliminate.Polarity.compress CoverEliminate.Stabilizer.reduce
attribute [local irreducible] AffineSharedElimination.Update.accepts CoverEliminate.AffineFrame.prepareFrame

theorem decideLive_poly : ComputableInPolyTime decideLive S Out := by
  let empty := (listIsEmpty' BatchBinary.encRow).comp (snd G C)
  unfold decideLive
  exact empty.ite (const (some true)) AffineBinaryAbsorption.solveBinary_poly

theorem solve_poly : ComputableInPolyTime solve Net Out := by
  let d := encPair (encPair Net G) encStage
  let stage := snd (encPair Net G) encStage
  let raw := (fst (encPair Net G) encStage).fst'
  let eqs := (fst (encPair Net G) encStage).snd'
  let check := AffineSharedElimination.Update.accepts_poly.comp (stage.prod (const (encOut := G) []))
  let left := CoverEliminate.Clauses.decode_poly.comp (CoverEliminate.AffineFrame.withTape_poly.comp (stage.prod raw))
  let decide := decideLive_poly.comp (eqs.prod left)
  let prepare := (id' (encIn := Net)).prod CoverEliminate.AffineFrame.frame_poly
  let next := (id' (encIn := encPair Net G)).prod (CoverEliminate.AffineFrame.prepareFrame_poly.comp (snd Net G))
  exact ((check.ite decide (const (some false))).comp next).comp prepare

private theorem orElse_poly {left right : CoverEliminate.Network → Option Bool}
    (first : ComputableInPolyTime left Net Out) (next : ComputableInPolyTime right Net Out) :
    ComputableInPolyTime (fun ts => (left ts).orElse fun _ => right ts) Net Out := by
  let use := optionElimWithInput (body := fun (_ : CoverEliminate.Network) b => some b)
    first next ((optionSome B).comp (snd Net B))
  exact use.of_enc_eq (fun ts => by cases left ts <;> rfl)

private theorem afterMerge_poly : ComputableInPolyTime afterMerge Net Out :=
  orElse_poly solve_poly (Closure.finishStable_poly.comp CoverEliminate.Stabilizer.reduce_poly)

theorem afterPolarity_poly : ComputableInPolyTime afterPolarity Net Out :=
  orElse_poly Gauge.finish_poly (afterMerge_poly.comp CoverEliminate.Stabilizer.merged_poly)

private theorem evaluation_poly :
    ComputableInPolyTime (fun p : List Tile × Nat => evaluation p.1 p.2) (encPair Ts N) Out := by
  let root := encPair Ts N
  let args := fst root T
  let item := snd root T
  let pairs := table_poly.comp (args.snd'.prod item)
  let net := mapWithInput (f := fun (p : List Tile × Nat) t => table p.2 t) (fst Ts N) pairs
  exact afterPolarity_poly.comp (CoverEliminate.Polarity.compress_poly.comp net)

theorem probe_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => probe p.1 p.2) (encPair C N) Out := by
  let recipe := encPair C N
  let found := Polarity.build_poly.comp (fst C N)
  let check := evaluation_poly.comp ((snd recipe Ts).prod (fst recipe Ts).snd')
  let out := optionElimWithInput (body := fun (p : CNF Nat × Nat) boxes => evaluation boxes p.2)
    found (const none) check
  refine out.of_enc_eq ?_
  intro p
  unfold probe
  dsimp only [Function.comp_apply]
  cases Polarity.build p.1 <;> rfl

theorem sat_poly : ComputableInPolyTime sat C Out :=
  probe_poly.comp ((id' (encIn := C)).prod BinaryTorsoPath.Cycle.fresh_poly)

#print axioms solve_poly
#print axioms afterPolarity_poly
#print axioms probe_poly
#print axioms sat_poly

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Affine
