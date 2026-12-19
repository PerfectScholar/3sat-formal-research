import ResidualSeedAutarkyCompactBoundaryTablesPolarity
import ResidualSeedAutarkyCompactBoundaryTablesNative
import ResidualProbeSharedSeedPairCoverEliminatePolarityNative
import ResidualBinaryTorsoPathCycleNative

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Polarity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardedRegions (collectAll)
open TwoTerminal.SignedIncidence.Components (discover_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ss := encList Ns
private abbrev C := encCNF
private abbrev Q := encPair C Ns
private abbrev T := encPair Ns (encPair Ns (encList (encPair Ns (encPair B Ns))))
private abbrev Ts := encList T
private abbrev F := encPair Ns (encList (encPair Ns N))
private abbrev Net := encList F
private abbrev Out := encOption B

set_option maxRecDepth 20500
set_option maxHeartbeats 3400000
attribute [local irreducible] ComputableInPolyTime region table
attribute [local irreducible] order CoverEliminate.Order.answer CoverEliminate.Polarity.compress

private theorem gather_poly :
    ComputableInPolyTime (fun p : Query × List (List Nat) => gather p.1 p.2)
      (encPair Q Ss) (encOption Ts) := by
  let d := encPair Q Ss
  let accepted := allWithInput (test := fun (_ : List (List Nat)) s => decide (s.length ≤ 3))
    (id' (encIn := Ss)) (unary_le' ((length_list N).comp (snd Ss Ns)) (const 3))
  let check := accepted.comp scopes_poly
  let args := fst d Ns
  let item := snd d Ns
  let tile := region_poly.comp (args.fst'.prod item)
  let records := mapWithInput (f := fun (p : Query × List (List Nat)) s => region p.1 s) (snd Q Ss) tile
  let found := (GuardedRegions.collectAll_poly T).comp records
  let out := assembled_poly.comp ((fst d Ts).fst'.prod (snd d Ts))
  let made := optionMapWithInput
    (f := fun (p : Query × List (List Nat)) rs => assembled p.1 rs) found out
  unfold gather
  exact check.ite made (const none)

theorem build_poly : ComputableInPolyTime build C (encOption Ts) := by
  have input := (id' (encIn := C)).prod Symbolic.repeated_poly
  have compile := gather_poly.comp ((id' (encIn := Q)).prod (discover_poly.comp PairCut.cutQuery_poly))
  exact compile.comp input

theorem evaluation_poly :
    ComputableInPolyTime (fun p : List Tile × Nat => evaluation p.1 p.2) (encPair Ts N) Out := by
  let root := encPair Ts N
  let args := fst root T
  let item := snd root T
  let pairs := table_poly.comp (args.snd'.prod item)
  let net := mapWithInput (f := fun (p : List Tile × Nat) t => table p.2 t) (fst Ts N) pairs
  let reduced := CoverEliminate.Polarity.compress_poly.comp net
  let scopes := (map (fst Ns (encList (encPair Ns N)))).comp (id' (encIn := Net))
  let plan := order_poly.comp scopes
  let fields := fst Net Ns
  let ps := snd Net Ns
  have answer := (CoverEliminate.Order.answer_poly 3).comp (((const (encOut := N) 0).prod fields).prod ps)
  have decide := optionElimWithInput
    (body := fun ts xs => CoverEliminate.Order.answer 0 3 xs ts) plan (const none) answer
  refine (decide.comp reduced).of_enc_eq ?_
  intro p
  unfold evaluation CoverEliminate.Scope.erase network
  dsimp only [Function.comp_apply]
  cases order ((CoverEliminate.Polarity.compress (List.map (table p.2) p.1)).map Prod.fst) <;> rfl

theorem probe_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => probe p.1 p.2) (encPair C N) Out := by
  let recipe := encPair C N
  let found := build_poly.comp (fst C N)
  let check := evaluation_poly.comp ((snd recipe Ts).prod (fst recipe Ts).snd')
  let out := optionElimWithInput (body := fun (p : CNF Nat × Nat) boxes => evaluation boxes p.2)
    found (const none) check
  refine out.of_enc_eq ?_
  intro p
  unfold probe
  dsimp only [Function.comp_apply]
  cases build p.1 <;> rfl

theorem sat_poly : ComputableInPolyTime sat C Out :=
  probe_poly.comp ((id' (encIn := C)).prod BinaryTorsoPath.Cycle.fresh_poly)

#print axioms build_poly
#print axioms evaluation_poly
#print axioms probe_poly
#print axioms sat_poly

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Polarity
