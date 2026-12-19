import ResidualProbeSharedSeedPairCoverDemandIntersectionScreenNative
import ResidualProbeSharedSeedPairCoverDemandIntersectionCoverage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection.Screen

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CoverSeparator (Plan Checked cacheAt remaining)
open TwinQuotient (WeightedQuery weightedWithin)
open CoverEliminate.Scope (ready)

def atCut (cap width : Nat) (q : WeightedQuery) (cut : List Nat) : Option Bool :=
  (cacheAt cap q (vertices q.1.1) (activeCut q cut)).elim none (decidePlan cap width q)

theorem atCut_exact {cap width : Nat} {q : WeightedQuery} {offered : List Nat} {b : Bool}
    (h : atCut cap width q offered = some b) : b = true ↔ weightedWithin q := by
  let region := vertices q.1.1
  let cut := activeCut q offered
  have inside : cut ⊆ region := fun _ hx => List.contains_iff_mem.mp (List.mem_filter.mp hx).2
  let rest := CoverAdditive.compile cap q (remaining region cut.dedup)
  let make (fs : CoverAdditive.Factors) : Plan :=
    ((cut.dedup,CoverSeparator.retained q.1.1 region cut.dedup),fs)
  change (rest.map make).elim none (decidePlan cap width q) = some b at h
  cases parts : rest with
  | none => simp only [parts,Option.map_none,Option.elim_none,reduceCtorEq] at h
  | some fs =>
    have checked : Checked q region cut.length cap (make fs) :=
      ⟨fun _ hx => inside (List.mem_dedup.mp hx),List.nodup_dedup _,
        (List.dedup_sublist _).length_le,rfl,parts⟩
    exact decidePlan_exact checked (by simpa only [parts,Option.map_some,Option.elim_some] using h)

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Es := encList (encPair N N)
private abbrev P := encPair (encPair Ns Es) (encList (encPair Ns (encPair (encList (encPair Ns N)) N)))
private abbrev W := encPair (encPair Es Es) N

theorem atCut_poly (cap width : Nat) : ComputableInPolyTime
    (fun p : WeightedQuery × List Nat => atCut cap width p.1 p.2) (encPair W Ns) (encOption encBool) := by
  let input := encPair W Ns
  let q := fst W Ns
  let ctx := fst input N
  have active : ComputableInPolyTime (fun p : WeightedQuery × List Nat => activeCut p.1 p.2) input Ns :=
    filterWithInput (test := fun (p : WeightedQuery × List Nat) x => (vertices p.1.1.1).contains x)
      (snd W Ns) (contains (vertices_poly.comp ctx.fst'.fst'.fst') (snd input N))
  have plan := (CoverSeparator.cacheAt_poly cap).comp ((q.prod (vertices_poly.comp q.fst'.fst')).prod active)
  have answer := (decidePlan_poly cap width).comp ((fst input P).fst'.prod (snd input P))
  exact optionElimWithInput (body := fun (p : WeightedQuery × List Nat) plan =>
    decidePlan cap width p.1 plan) plan (const none) answer

namespace Examples

def twoBlocks : Edges :=
  [(0,10),(0,11),(0,12),(0,13),(1,10),(1,11),(1,12),(1,14),
   (2,15),(2,16),(2,17),(2,18),(3,15),(3,16),(3,17),(3,19),(4,15),(4,16),(4,17),(4,20)]

def offered : List Nat := [10,11,12,13,14,15,16,17,18,19,20]

def query (budget : Nat) : WeightedQuery :=
  ((twoBlocks,(vertices twoBlocks).map fun v => (v,1)),budget)

set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

theorem first_stuck :
    (cacheAt 1 (query 5) (vertices twoBlocks) offered).map (fun p =>
      (choose (requirements twoBlocks p)).map (fun s => ready 2 (intersectionScopes twoBlocks p s))) =
        some (some false) ∧
    Intersection.atCut 1 2 (query 5) offered = none := by decide

theorem screen_crosses :
    (cacheAt 1 (query 5) (vertices twoBlocks) offered).map (fun p =>
      (chooseReady 2 twoBlocks p).map (fun s => ready 2 (intersectionScopes twoBlocks p s))) =
        some (some true) ∧
    atCut 1 2 (query 5) offered = some true := by decide

theorem screen_rejects : atCut 1 2 (query 4) offered = some false := by decide

private def neutralGraph : Edges := [(0,7),(1,7),(0,8),(1,8),(0,9),(1,10)]
private def neutralQuery : WeightedQuery :=
  ((neutralGraph,(vertices neutralGraph).map fun v => (v,1)),2)
private def neutralCut : List Nat := [7,8,9,10]

theorem equal_count_barrier :
    atCut 1 1 neutralQuery neutralCut = none ∧
    (cacheAt 1 neutralQuery (vertices neutralGraph) neutralCut).map (fun p =>
      let keys := requirements neutralGraph p
      ((obligations keys).length,(coverEdges keys [7,8]).length + (arrows keys [7,8]).length,
        CoverEliminate.decideWithin 1 2 (withIntersection 1 neutralQuery p [7,8]))) =
      some (6,6,some true) := by decide

end Examples
end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection.Screen
