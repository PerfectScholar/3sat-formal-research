import ResidualPrivateLinkCommonBoundaryNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
  (NoTriangle)

def source (same : Bool) : CNF Nat :=
  [[(0,true),(2,true),(10,true)],[(1,true),(3,true),(10,false)],
   [(0,true),(4,true),(11,true)],[(1,same),(5,true),(11,false)],
   [(1,true),(6,true),(7,true)]]

def common : Key := ((0,true),(1,true))

theorem same_incidence :
    (source true).map (List.map Prod.fst) = (source false).map (List.map Prod.fst) := rfl

theorem source_shape (same : Bool) : HornPair.LinearThree (source same) ∧ NoTriangle (source same) := by
  cases same <;> unfold source HornPair.LinearThree NoTriangle <;> decide +kernel

theorem isolated_guard_stalls (same : Bool) : Repack.prepare (source same) = source same := by
  cases same <;> decide +kernel

theorem shared_scan_reduces :
    ((snapshot (source true)).2.map List.length = [3,4,4]) ∧
    (group (snapshot (source true)).2 common).length = 2 ∧
      (offer (source true)).map (List.map List.length) = some [3,3,3,3] := by
  decide +kernel

theorem sign_change_blocks_shared_scan :
    ((snapshot (source false)).2.map List.length = [3,4,4]) ∧ offer (source false) = none := by
  decide +kernel

def wideFamily (n : Nat) : CNF Nat :=
  (List.range n).map fun i => [(0,true),(1,true),(2*i+2,true),(2*i+3,true)]

private theorem family_width {n : Nat} {r : Clause Nat} (used : r ∈ wideFamily n) :
    r.length = 4 ∧ common.1 ∈ r ∧ common.2 ∈ r ∧ r.Nodup := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  simp [common]

private theorem family_demand (n : Nat) : BatchPacking.demand (wideFamily n) = n := by
  have all (rs : CNF Nat) (h : ∀ r ∈ rs, r.length = 4) :
      BatchPacking.demand rs = rs.length := by
    induction rs with
    | nil => rfl
    | cons r rest ih =>
      have width := h r List.mem_cons_self
      rw [BatchPacking.demand_cons,ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
      simp [BatchPacking.need,width,Nat.add_comm]
  rw [all _ (fun _ h => (family_width h).1)]
  simp [wideFamily]

theorem shared_family_exact_saving (n : Nat) (hn : 2 ≤ n) (x : Nat) :
    let g := wideFamily n
    let coded := factored x g common
    (BatchPacking.demand coded = 0) ∧ coded.length = n+1 ∧
      g.length + BatchPacking.demand g = coded.length + (n-1) := by
  let g := wideFamily n
  let coded := factored x g common
  have rows : g.length = n := by simp [g,wideFamily]
  have demand := family_demand n
  have coversAll : group g common = g := List.filter_eq_self.mpr (fun r hr => by
    obtain ⟨width,left,right,_⟩ := family_width hr
    simp [covers,width,left,right])
  have count := factor_count x g common
  have total := factor_demand x g common (by decide) (fun _ hr => (family_width hr).2.2.2)
  change BatchPacking.demand coded + (group g common).length = BatchPacking.demand g at total
  rw [coversAll,rows] at total
  change BatchPacking.demand g = n at demand
  change coded.length = g.length+1 at count
  change BatchPacking.demand coded = 0 ∧ coded.length = n+1 ∧
    g.length + BatchPacking.demand g = coded.length + (n-1)
  exact ⟨by omega,by omega,by omega⟩

#print axioms same_incidence
#print axioms source_shape
#print axioms isolated_guard_stalls
#print axioms shared_scan_reduces
#print axioms sign_change_blocks_shared_scan
#print axioms shared_family_exact_saving

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.Controls
