import ResidualProbeSharedSeedPairCoverCliqueRungRecognize
import ResidualProbeSharedSeedPairCoverCliqueRungNative
import ResidualProbeSharedSeedPairCoverDemandIntersectionInterfacePortfolio
import ResidualProbeSharedSeedPairBipartiteNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CliqueRungs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (WeightedQuery readWeight weightedWithin)
open CoverEliminate.SharedDemand.Intersection.Scheduled

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encPair (encPair Es Es) N
private abbrev Start := encPair Es E

set_option maxHeartbeats 1700000

theorem bank_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) => bank p.1 p.2.1 p.2.2) Start Ns := by
  let ctx := fst Start N
  let x := snd Start N
  have active := vertices_poly.comp (fst Es E)
  have first := bool_not.comp (beq x ctx.snd'.fst')
  have second := bool_not.comp (beq x ctx.snd'.snd')
  have adj := edgeIn_poly.comp (ctx.fst'.prod (ctx.snd'.fst'.prod x))
  have members := filterWithInput (test := fun (p : Edges × (Nat × Nat)) x =>
    (x != p.2.1) && ((x != p.2.2) && edgeIn p.1 (p.2.1,x))) active (bool_and' first (bool_and' second adj))
  exact cons' (snd Es E).fst' members

private theorem mate_poly :
    ComputableInPolyTime (fun p : (Edges × List Nat) × Nat => mate p.1.1 p.1.2 p.2)
      (encPair (encPair Es Ns) N) N := by
  let input := encPair (encPair Es Ns) N
  let ctx := fst input N
  let y := snd input N
  let partners := (fst (encPair Es Ns) N).snd'
  have first := findWithInput (test := fun (p : (Edges × List Nat) × Nat) y => edgeIn p.1.1 (p.2,y))
    partners (edgeIn_poly.comp (ctx.fst'.fst'.prod (ctx.snd'.prod y)))
  exact optionGetDWithInput first (snd (encPair Es Ns) N)

theorem propose_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) => propose p.1 p.2) Start Es := by
  let input := fst Start N
  let g := input.fst'
  let e := input.snd'
  let x := snd Start N
  have other := bank_poly.comp (g.prod (e.snd'.prod e.fst'))
  have rhs := mate_poly.comp ((g.prod other).prod x)
  exact mapWithInput (f := fun (p : Edges × (Nat × Nat)) x => (x,mate p.1 (bank p.1 p.2.2 p.2.1) x))
    bank_poly (x.prod rhs)

attribute [local irreducible] propose check

private theorem offer_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) => offer p.1 p.2)
    Start (encOption Es) := by
  have tested := check_poly.comp ((fst Es E).prod propose_poly)
  exact tested.ite ((optionSome Es).comp propose_poly) (const none)

theorem discover_poly : ComputableInPolyTime discover Es (encOption Es) := by
  have candidates := listAppend' (id' (encIn := Es)) (map ((snd N N).prod (fst N N)))
  have find := CoverEliminate.Order.Blocks.findSome_poly (offer := offer) candidates offer_poly
  exact (listIsEmpty' E).ite (const (some [])) find

attribute [local irreducible] discover affordable weigh

theorem run_poly : ComputableInPolyTime run W (encOption B) := by
  let q := fst W Es
  let rs := snd W Es
  have layout := discover_poly.comp (fst (encPair Es Es) N).fst'
  have priced := weigh_poly.comp (q.fst'.snd'.prod rs)
  have answer := affordable_poly.comp (priced.prod q.snd')
  exact optionMapWithInput (f := fun (q : WeightedQuery) rs => affordable (weigh (readWeight q.1.2) rs) q.2)
    layout answer

def portfolio (k cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (run q).orElse (fun _ => InterfacePortfolio.run k cap width q)

theorem portfolio_exact {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (result : portfolio k cap width q = some b) : b = true ↔ weightedWithin q := by
  cases new : run q with
  | none => exact InterfacePortfolio.run_exact (by simpa [portfolio,new] using result)
  | some out => exact run_exact (by simpa [portfolio,new] using result)

theorem portfolio_preserves {k cap width : Nat} {q : WeightedQuery} {b : Bool}
    (old : InterfacePortfolio.run k cap width q = some b) : portfolio k cap width q = some b := by
  cases new : run q with
  | none => simpa [portfolio,new] using old
  | some out =>
    have same := Bool.eq_iff_iff.mpr ((run_exact new).trans (InterfacePortfolio.run_exact old).symm)
    simp [portfolio,new,same]

attribute [local irreducible] run InterfacePortfolio.run

theorem portfolio_poly (k cap width : Nat) : ComputableInPolyTime (portfolio k cap width) W (encOption B) := by
  have branches := optionElimWithInput (body := fun (_ : WeightedQuery) b => some b)
    run_poly (InterfacePortfolio.run_poly k cap width) ((optionSome B).comp (snd W B))
  exact branches.of_enc_eq (fun q => by cases h : run q <;> simp [portfolio,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CliqueRungs
