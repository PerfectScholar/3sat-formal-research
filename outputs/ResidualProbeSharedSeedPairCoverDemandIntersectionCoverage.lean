import ResidualProbeSharedSeedPairCoverDemandIntersectionNative
import ResidualProbeSharedSeedPairCoverDemandIntersectionSearch
import ResidualProbeSharedSeedPairCoverSharedDemandCoverage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CoverSeparator (Plan Checked cacheAt remaining)
open TwinQuotient (WeightedQuery weightedWithin)

theorem preserves_plain {cap width : Nat} {q : WeightedQuery} {p : Plan} {b : Bool}
    (known : CoverEliminate.decideWithin width q.2 (SharedDemand.costTables cap q p) = some b) :
    decidePlan cap width q p = some b := by
  cases chosen : choose (requirements q.1.1 p) with
  | none => simpa [decidePlan,chosen] using known
  | some s =>
    cases trial : CoverEliminate.decideWithin width q.2 (withIntersection cap q p s) with
    | none => simpa [decidePlan,chosen,trial] using known
    | some b' =>
      have same : b' = b := Bool.eq_iff_iff.mpr ((CoverEliminate.decideWithin_exact trial).trans
        ((intersection_exact cap q p s).trans (CoverEliminate.decideWithin_exact known).symm))
      simp [decidePlan,chosen,trial,same]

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

def overlapGraph : Edges := [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(0,5),(1,6)]
def overlapCut : List Nat := [2,3,4,5,6]
def query (limit : Nat) : WeightedQuery := ((overlapGraph,(vertices overlapGraph).map fun x => (x,1)),limit)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem recognition_control :
    (cacheAt 1 (query 2) (vertices overlapGraph) overlapCut).bind (fun p =>
      let keys := requirements overlapGraph p
      (choose keys).map fun s =>
        ((obligations keys).length,(coverEdges keys s).length + (arrows keys s).length)) =
      some (8,7) := by decide

theorem overlap_control :
    SharedDemand.atCut 1 1 (query 2) overlapCut = none ∧
    SharedDemand.atCut 1 2 (query 2) overlapCut = some true ∧
    atCut 1 1 (query 2) overlapCut = some true ∧
    atCut 1 1 (query 1) overlapCut = some false := by decide

private def growthKeys : List Requirement := [(false,[0,1,2]),(false,[0,1,2,3])]
private def common : List Nat := [0,1,2]
private def detours : Edges :=
  [(0,20),(20,1),(0,21),(21,3),(2,22),(22,1),(2,23),(23,3),(4,24),(24,1),(4,25),(25,3)]
private def before : CoverEliminate.Network :=
  (detours ++ obligations growthKeys).map (CoverEliminate.edgeTable 0)
private def after : CoverEliminate.Network :=
  ((detours ++ coverEdges growthKeys common).map (CoverEliminate.edgeTable 0)) ++
    (arrows growthKeys common).map (implyTable 0)

theorem width_growth :
    (coverEdges growthKeys common).length + (arrows growthKeys common).length < (obligations growthKeys).length ∧
      CoverEliminate.decideWithin 2 0 before = some true ∧
      CoverEliminate.decideWithin 1 0 after = none ∧
      CoverEliminate.decideWithin 2 0 after = none ∧
      CoverEliminate.decideWithin 3 0 after = some true := by decide

end Examples

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection
