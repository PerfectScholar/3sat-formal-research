import ResidualColourNeighbourhoodBoundaryNAECappedCutPadding

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.CappedCut

open Cslib.Logic.PL Cslib.Complexity PhaseJoin.Cofactor
open FiveBoundary (Names)
open TwoTerminal.SignedIncidence.Components (discover discover_mem catalogue_closed seed_hit)
open TwoTerminal (mem_local)

set_option maxRecDepth 21500
set_option maxHeartbeats 6500000

def hiddenNames (f : Formula) (ports : Names) : Trim.Query :=
  (f,f.distinctVars.filter fun x => !ports.contains x)

theorem active_exact (f : Formula) (ports : Names) (x : Nat) :
    x ∈ Blocks.active (hiddenNames f ports) ↔ x ∈ f.vars ∧ x ∉ ports := by
  simp [hiddenNames,Blocks.mem_active,CNF.mem_distinctVars]

private theorem spare {pool ports : Names} (distinct : pool.Nodup) (more : ports.length < pool.length) :
    ∃ x ∈ pool, x ∉ ports := by
  by_contra! inside
  exact (Nat.not_le_of_lt more) (distinct.length_le_of_subset inside)

theorem active_count {pins cap : Nat} {f : Formula} {ports : Names} (small : ports.length ≤ pins) :
    cap < (Blocks.active (hiddenNames (pad pins cap f) ports)).length := by
  let ground := List.range (offset pins cap)
  let remaining := ground.filter (fun x => !ports.contains x)
  let removed := ground.filter (fun x => ports.contains x)
  have sub : remaining ⊆ Blocks.active (hiddenNames (pad pins cap f) ports) := by
    intro x unused
    obtain ⟨listed,off⟩ := List.mem_filter.mp unused
    exact (active_exact ..).mpr
      ⟨ground_live pins cap f (List.mem_range.mp listed),by simpa using off⟩
  have liveBound : remaining.length ≤ (Blocks.active (hiddenNames (pad pins cap f) ports)).length :=
    ((List.nodup_range).filter _).length_le_of_subset sub
  have removedBound : removed.length ≤ ports.length := by
    apply ((List.nodup_range).filter _).length_le_of_subset
    intro x used
    exact List.contains_iff_mem.mp (List.mem_filter.mp used).2
  have split : removed.length + remaining.length = ground.length := by
    simpa [removed,remaining,List.countP_eq_length_filter] using
      (List.length_eq_countP_add_countP (l := ground) (fun x => ports.contains x)).symm
  have large := ground_enough pins cap
  have count : ground.length = offset pins cap := List.length_range
  omega

section Components

variable {pins cap : Nat} {f : Formula} {ports : Names}

local notation "q" => hiddenNames (pad pins cap f) ports

private theorem closed_worker_to_hub {b : Names} (closed : Blocks.Closed q b)
    {x h : Nat} (worker : x ∈ workers pins cap f) (inside : x ∈ b)
    (isHub : h < hubCount pins) (off : h ∉ ports) : h ∈ b := by
  obtain ⟨r,listed,fromWorker,fromHub⟩ := meets_hub worker isHub
  have active : h ∈ (hiddenNames (pad pins cap f) ports).2 :=
    List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,listed,true,fromHub⟩),by simpa using off⟩
  exact closed r (mem_local.mpr ⟨listed,(x,true),fromWorker,inside⟩) (h,true) fromHub active

private theorem closed_hub_to_worker {b : Names} (closed : Blocks.Closed q b)
    {h x : Nat} (isHub : h < hubCount pins) (inside : h ∈ b)
    (worker : x ∈ workers pins cap f) (off : x ∉ ports) : x ∈ b := by
  obtain ⟨r,listed,fromWorker,fromHub⟩ := meets_hub worker isHub
  have active : x ∈ (hiddenNames (pad pins cap f) ports).2 :=
    List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr (worker_live worker),by simpa using off⟩
  exact closed r (mem_local.mpr ⟨listed,(h,true),fromHub,inside⟩) (x,true) fromWorker active

theorem region_covers_active (small : ports.length ≤ pins) {b : Names}
    (listed : b ∈ discover q) : Blocks.active q ⊆ b := by
  have inCat := discover_mem.mp listed
  have closed := catalogue_closed inCat
  obtain ⟨root,liveRoot,rootBlock⟩ := Blocks.block_cases inCat
  have rootIn : root ∈ b := rootBlock ▸ seed_hit liveRoot
  have rootLive := (active_exact ..).mp liveRoot
  obtain ⟨h,hub,offHub⟩ := spare (pool := List.range (hubCount pins)) (ports := ports)
    List.nodup_range (by rw [List.length_range]; exact small.trans_lt (hubs_enough pins))
  obtain ⟨w,worker,offWorker⟩ := spare (pool := reserves pins cap) (ports := ports)
    (reserves_unique pins cap) (by rw [reserves_length]; exact small.trans_lt (reserve_enough pins cap))
  have hubBound := List.mem_range.mp hub
  have workerName : w ∈ workers pins cap f := List.mem_append_left _ worker
  have hubIn : h ∈ b := by
    by_cases hubRoot : root < hubCount pins
    · exact closed_worker_to_hub closed workerName
        (closed_hub_to_worker closed hubRoot rootIn workerName offWorker) hubBound offHub
    · exact closed_worker_to_hub closed (live_worker rootLive.1 (by omega)) rootIn hubBound offHub
  have workerIn := closed_hub_to_worker closed hubBound hubIn workerName offWorker
  intro x active
  have live := (active_exact ..).mp active
  by_cases hubX : x < hubCount pins
  · exact closed_worker_to_hub closed workerName workerIn hubX live.2
  · exact closed_hub_to_worker closed hubBound hubIn (live_worker live.1 (by omega)) live.2

/-- Every discovered component after a permitted cut is too large for this cap. -/
theorem region_exceeds_cap (small : ports.length ≤ pins) {b : Names}
    (listed : b ∈ discover q) : cap < b.length := by
  have nodup : (Blocks.active q).Nodup := (CNF.nodup_distinctVars _).filter _
  exact (active_count small).trans_le (nodup.length_le_of_subset (region_covers_active small listed))

end Components

theorem carrier_empty (f : Formula) : FourBoundary.Affine.Joint.carrier ([],f) = f := by
  simp [FourBoundary.Affine.Joint.carrier]

theorem selected_empty {pins : Nat} (f : Formula) {ports : Names} (small : ports.length ≤ pins) :
    FiveBoundary.selected (([],pad pins 8 f),ports) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b chosen
  have listed : b ∈ discover (hiddenNames (pad pins 8 f) ports) := by
    have seen := (List.mem_filter.mp chosen).1
    simpa only [FiveBoundary.regions,FiveBoundary.hidden,carrier_empty,hiddenNames] using seen
  have cap : b.length ≤ 8 := of_decide_eq_true (List.mem_filter.mp chosen).2
  exact (Nat.not_le_of_lt (region_exceeds_cap small listed)) cap

theorem selected_four_empty {pins : Nat} (f : Formula) (p : FourBoundary.Pins) (enough : 4 ≤ pins) :
    FourBoundary.selected (FourBoundary.Affine.Joint.qry (([],pad pins 8 f),p)) = [] := by
  exact selected_empty f (ports := FourBoundary.pinNames p)
    (show (FourBoundary.pinNames p).length ≤ pins from enough)

#print axioms active_count
#print axioms region_covers_active
#print axioms region_exceeds_cap
#print axioms selected_empty
#print axioms selected_four_empty

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.CappedCut
