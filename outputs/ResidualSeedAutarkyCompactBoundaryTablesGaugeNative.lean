import ResidualSeedAutarkyCompactBoundaryTablesGauge
import ResidualSeedAutarkyCompactBoundaryTablesPolarityNative
import ResidualProbeSharedSeedPairCoverEliminateGaugeGroupingNative

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Gauge

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev C := encCNF
private abbrev T := encPair Ns (encPair Ns (encList (encPair Ns (encPair B Ns))))
private abbrev Ts := encList T
private abbrev F := encPair Ns (encList (encPair Ns N))
private abbrev Net := encList F
private abbrev Out := encOption B

set_option maxRecDepth 20500
set_option maxHeartbeats 3400000
attribute [local irreducible] ComputableInPolyTime table order finish Polarity.build
attribute [local irreducible] CoverEliminate.Order.answer CoverEliminate.Polarity.compress
attribute [local irreducible] CoverEliminate.Stabilizer.reduce CoverEliminate.Stabilizer.merged

theorem finish_poly : ComputableInPolyTime finish Net Out := by
  let plan := order_poly.comp (map (fst Ns (encList (encPair Ns N))))
  let fields := fst Net Ns
  let ps := snd Net Ns
  let answer := (CoverEliminate.Order.answer_poly 3).comp (((const (encOut := N) 0).prod fields).prod ps)
  let engine := optionElimWithInput (body := fun ts xs => CoverEliminate.Order.answer 0 3 xs ts)
    plan (const none) answer
  refine engine.of_enc_eq ?_
  intro ts
  unfold finish CoverEliminate.Scope.erase
  dsimp only [Function.comp_apply]
  cases order (List.map Prod.fst ts) <;> rfl

theorem afterPolarity_poly : ComputableInPolyTime afterPolarity Net Out := by
  let fallback := finish_poly.comp (CoverEliminate.Stabilizer.reduce_poly.comp CoverEliminate.Stabilizer.merged_poly)
  let engine := optionElimWithInput (body := fun (_ : CoverEliminate.Network) b => some b)
    finish_poly fallback ((optionSome B).comp (snd Net B))
  refine engine.of_enc_eq ?_
  intro ts
  unfold afterPolarity
  dsimp only [Function.comp_apply]
  cases finish ts <;> rfl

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

#print axioms afterPolarity_poly
#print axioms probe_poly
#print axioms sat_poly

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Gauge
