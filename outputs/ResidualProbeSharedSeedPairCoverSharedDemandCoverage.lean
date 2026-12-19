import ResidualProbeSharedSeedPairCoverSharedDemandNative
import ResidualProbeSharedSeedPairCoverSharedDemandStar

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CoverSeparator (Plan Checked remaining cacheAt)
open TwinQuotient (WeightedQuery weightedWithin)

def activeCut (q : WeightedQuery) (cut : List Nat) : List Nat :=
  cut.filter (vertices q.1.1).contains

def atCut (cap width : Nat) (q : WeightedQuery) (cut : List Nat) : Option Bool :=
  (cacheAt cap q (vertices q.1.1) (activeCut q cut)).elim none fun plan =>
    CoverEliminate.decideWithin width q.2 (costTables cap q plan)

theorem atCut_exact {cap width : Nat} {q : WeightedQuery} {offered : List Nat} {b : Bool}
    (ans : atCut cap width q offered = some b) :
    b = true ↔ weightedWithin q := by
  let region := vertices q.1.1
  let cut := activeCut q offered
  have inside : cut ⊆ region :=
    fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  let fs := CoverAdditive.compile cap q (remaining region cut.dedup)
  let make (factors : CoverAdditive.Factors) : Plan :=
    ((cut.dedup,CoverSeparator.retained q.1.1 region cut.dedup),factors)
  change (fs.map make).elim none _ = some b at ans
  cases ok : fs with
  | none => simp [ok] at ans
  | some factors =>
    let p : Plan := make factors
    have check : Checked q region cut.length cap p :=
      ⟨fun _ h => inside (List.mem_dedup.mp h),List.nodup_dedup _,(List.dedup_sublist _).length_le,rfl,ok⟩
    have out : CoverEliminate.decideWithin width q.2 (costTables cap q p) = some b := by
      simpa only [ok,Option.map_some,Option.elim_some] using ans
    exact (CoverEliminate.decideWithin_exact out).trans ((tables_exact check).trans (plan_exact check))

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Es := encList (encPair N N)
private abbrev P := encPair (encPair Ns Es) (encList (encPair Ns (encPair (encList (encPair Ns N)) N)))
private abbrev W := encPair (encPair Es Es) N

theorem atCut_poly (cap width : Nat) : ComputableInPolyTime
    (fun p : WeightedQuery × List Nat => atCut cap width p.1 p.2) (encPair W Ns) (encOption encBool) := by
  let q := fst W Ns
  let input := encPair W Ns
  let ctx := fst input N
  have active : ComputableInPolyTime (fun p : WeightedQuery × List Nat => activeCut p.1 p.2) input Ns :=
    filterWithInput (test := fun (p : WeightedQuery × List Nat) x => (vertices p.1.1.1).contains x)
      (snd W Ns) (contains (vertices_poly.comp ctx.fst'.fst'.fst') (snd input N))
  have built := (CoverSeparator.cacheAt_poly cap).comp ((q.prod (vertices_poly.comp q.fst'.fst')).prod active)
  let ctx := (fst (encPair W Ns) P).fst'
  let plan := snd (encPair W Ns) P
  have compiled := (costTables_poly cap).comp (ctx.prod plan)
  have solve := (CoverEliminate.decideWithin_poly width).comp (ctx.snd'.prod compiled)
  exact optionElimWithInput (body := fun (p : WeightedQuery × List Nat) plan =>
    CoverEliminate.decideWithin width p.1.2 (costTables cap p.1 plan)) built (const none) solve

theorem common_flags {g : Edges} {p : Plan} {f h : CoverAdditive.Factor} {x y : Nat}
    (same : requirement g p.1.1 f.1 x = requirement g p.1.1 h.1 y) :
    flag (requirements g p) (requirement g p.1.1 f.1 x) =
      flag (requirements g p) (requirement g p.1.1 h.1 y) := congrArg _ same

namespace Examples

def graph : Edges := [(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(0,5),(1,5)]
def cut : List Nat := [2,3,4,5]
def query (b : Nat) : WeightedQuery := ((graph, (vertices graph).map fun x => (x,1)), b)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem shared_control :
    (cacheAt 1 (query 2) (vertices graph) cut).map (fun p =>
      (p.2.length,(requirements graph p).length,(obligations (requirements graph p)).length,
        p.2.map fun f => (factorFlags graph p f).length)) = some (2,1,4,[1,1]) := by decide

theorem cover_control :
    CoverEliminate.run 1 (query 2) = none ∧
    atCut 1 1 (query 2) cut = some true ∧ atCut 1 1 (query 1) cut = some false := by decide

theorem automatic_control :
    run 1 2 (query 2) = some true ∧ run 1 2 (query 1) = some false := by decide

theorem flag_control :
    edgeCover (obligations [(false,[2,3])]) ([original 2,original 3,flag [(false,[2,3])] (false,[2,3])]).toFinset ∧
    needed [2,3] (false,[2,3]) = false := by
  constructor
  · intro e he
    simp [obligations,forceEdges] at he
    rcases he with rfl | rfl <;> simp
  · decide

private def distinct : WeightedQuery := (([(0,2),(1,3)],[(0,1),(1,9),(2,9),(3,1)]),2)

private def fused : CoverEliminate.Network :=
  [cutTable distinct.1.2 2,cutTable distinct.1.2 3,
    CoverEliminate.edgeTable 2 (original 2,1),CoverEliminate.edgeTable 2 (original 3,1),
    CoverEliminate.vertexTable [(1,1)] 1,CoverEliminate.vertexTable [(1,9)] 1]

theorem distinct_control :
    atCut 1 1 distinct [2,3,999] = some true ∧
    CoverEliminate.decideWithin 1 2 fused = some false := by decide

private def clique : WeightedQuery :=
  (([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)],[(0,1),(1,1),(2,1),(3,1)]),3)

theorem dense_control : run 1 2 clique = none ∧ run 1 3 clique = some true := by decide

end Examples
end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand
