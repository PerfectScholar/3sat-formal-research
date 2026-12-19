import ResidualProbeSharedSeedPairCoverIndependentJoin
import ResidualProbeSharedSeedPairCoverLeafCreditNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.IndependentJoin

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin encWeightedQuery)
open FactoredRewrite.Partial.Closure

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encWeightedQuery
private abbrev OB := encOption B
private abbrev OW := encOption W
private abbrev G := encPair Es Ns
private abbrev X := encPair W Ns

set_option maxHeartbeats 1400000

private theorem adjacent_poly :
    ComputableInPolyTime (fun p : Edges × (Nat × Nat) => adjacent p.1 p.2.1 p.2.2)
      (encPair Es E) B := by
  let g := fst Es E
  let e := snd Es E
  exact bool_or' (contains g e) (contains g (e.snd'.prod e.fst'))

theorem side_at_poly :
    ComputableInPolyTime (fun p : Edges × Nat => sideAt p.1 p.2) (encPair Es N) Ns := by
  let p := fst (encPair Es N) N
  let x := snd (encPair Es N) N
  let near := adjacent_poly.comp (p.fst'.prod (p.snd'.prod x))
  exact filterWithInput (test := fun (p : Edges × Nat) x => !adjacent p.1 p.2 x)
    (vertices_poly.comp (fst Es N)) (bool_not.comp near)

theorem outside_poly : ComputableInPolyTime (fun p : Edges × List Nat => outside p.1 p.2) G Ns := by
  let p := fst G N
  let x := snd G N
  exact filterWithInput (test := fun (p : Edges × List Nat) x => !p.2.contains x)
    (vertices_poly.comp (fst Es Ns)) (bool_not.comp (contains p.snd' x))

theorem no_internal_poly : ComputableInPolyTime (fun p : Edges × List Nat => noInternal p.1 p.2) G B := by
  let side := (fst G E).snd'
  let e := snd G E
  exact allWithInput (test := fun (p : Edges × List Nat) e => !(p.2.contains e.1 && p.2.contains e.2))
    (fst Es Ns) (bool_not.comp (bool_and' (contains side e.fst') (contains side e.snd')))

theorem all_cross_poly :
    ComputableInPolyTime (fun p : (Edges × List Nat) × List Nat => allCross p.1.1 p.1.2 p.2)
      (encPair G Ns) B := by
  let C := encPair G Ns
  let row := encPair C N
  let p := fst row N
  let z := snd row N
  let adj := adjacent_poly.comp (p.fst'.fst'.fst'.prod (p.snd'.prod z))
  have test := allWithInput
    (test := fun (p : ((Edges × List Nat) × List Nat) × Nat) z => adjacent p.1.1.1 p.2 z)
    (fst C N).snd' adj
  exact allWithInput (test := fun (p : (Edges × List Nat) × List Nat) x => p.2.all (adjacent p.1.1 x))
    (fst G Ns).snd' test

theorem checked_poly : ComputableInPolyTime (fun p : Edges × List Nat => checked p.1 p.2) G B := by
  let nonempty := bool_not.comp ((listIsEmpty' N).comp (snd Es Ns))
  exact bool_and' (bool_and' nonempty no_internal_poly)
    (all_cross_poly.comp (id'.prod outside_poly))

attribute [local irreducible] sideAt outside checked

theorem try_seed_poly : ComputableInPolyTime (fun p : Edges × Nat => trySeed p.1 p.2)
    (encPair Es N) (encOption Ns) := by
  let packet := (fst Es N).prod side_at_poly
  let test := checked_poly.ite ((optionSome Ns).comp (snd Es Ns)) (const none)
  exact (test.comp packet).of_enc_eq (fun p => by
    cases found : checked p.1 (sideAt p.1 p.2) <;> simp [trySeed,found])

theorem discover_poly : ComputableInPolyTime discover Es (encOption Ns) :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := trySeed) vertices_poly try_seed_poly

theorem exterior_cost_poly : ComputableInPolyTime (fun p : WeightedQuery × List Nat => exteriorCost p.1 p.2) X N := by
  let q := fst W Ns
  let side := snd W Ns
  let ext := outside_poly.comp (q.fst'.fst'.prod side)
  exact CoverPlateau.listScore_poly.comp (q.fst'.snd'.prod ext)

attribute [local irreducible] exteriorCost FixedPadding.commitPeel discover

theorem apply_side_poly : ComputableInPolyTime (fun p : WeightedQuery × List Nat => applySide p.1 p.2) X W := by
  let cheap := binary_le' exterior_cost_poly (fst W Ns).snd'
  exact (cheap.ite (const accepted) FixedPadding.commitPeel_poly).of_enc_eq (fun p => by
    by_cases paid : exteriorCost p.1 p.2 ≤ p.1.2 <;> simp [applySide,paid])

theorem reduce_poly : ComputableInPolyTime reduce W OW :=
  optionMapWithInput (f := fun q side => applySide q side)
    (discover_poly.comp (fst (encPair Es Es) N).fst') apply_side_poly

def solve (q : WeightedQuery) : Option Bool := (reduce q).bind LeafCredit.solve

theorem solve_exact {q : WeightedQuery} {b : Bool} (answer : solve q = some b) :
    b = true ↔ weightedWithin q := by
  cases found : reduce q with
  | none => simp [solve,found] at answer
  | some next =>
    have hit : LeafCredit.solve next = some b := by simpa [solve,found] using answer
    exact (LeafCredit.solve_exact hit).trans (reduce_exact found)

theorem solve_after_reduce {q next : WeightedQuery} {b : Bool} (found : reduce q = some next)
    (answer : LeafCredit.solve next = some b) : solve q = some b := by
  simp [solve,found,answer]

theorem solve_poly : ComputableInPolyTime solve W OB :=
  (optionElimWithInput (body := fun (_ : WeightedQuery) next => LeafCredit.solve next)
    reduce_poly (const none) (LeafCredit.solve_poly.comp (snd W W))).of_enc_eq
    (fun q => by cases found : reduce q <;> simp [solve,found])

def portfolio (width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve q).orElse (fun _ => AvoidingTriangle.portfolio width q)

theorem portfolio_exact {width : Nat} {q : WeightedQuery} {b : Bool} (answer : portfolio width q = some b) :
    b = true ↔ weightedWithin q := by
  cases found : solve q with
  | none => exact AvoidingTriangle.portfolio_exact (by simpa [portfolio,found] using answer)
  | some value =>
    have same : value = b := by simpa [portfolio,found] using answer
    exact same ▸ solve_exact found

theorem portfolio_preserves {width : Nat} {q : WeightedQuery} {b : Bool}
    (prior : AvoidingTriangle.portfolio width q = some b) : portfolio width q = some b := by
  cases found : solve q with
  | none => simp [portfolio,found,prior]
  | some value =>
    have same : value = b := Bool.eq_iff_iff.mpr
      ((solve_exact found).trans (AvoidingTriangle.portfolio_exact prior).symm)
    simp [portfolio,found,same]

theorem portfolio_poly (width : Nat) : ComputableInPolyTime (portfolio width) W OB := by
  have together := optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) solve_poly
    (AvoidingTriangle.portfolio_poly width) ((optionSome B).comp (snd W B))
  exact together.of_enc_eq (fun q => by cases found : solve q <;> simp [portfolio,found])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.IndependentJoin
