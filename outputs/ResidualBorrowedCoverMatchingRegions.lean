import ResidualBorrowedCoverSupportedMatchingSolver
import ResidualPhaseChoiceMatchingComponentsNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions region_cover region_closed region_agree)
open CanonicalResidual.ChainMatching (clash)
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1400000

abbrev Names := List Nat
abbrev Parts := List Names

def rowNo (j : Job) : Nat := ((leftKey j).headD (0,true)).1

def regionLink (a b : Job) : Clause' := [(rowNo a,true),(rowNo b,true)]

def scaffold (rows : Names) (js : List Job) : Rows :=
  rows.map rowKey ++ js.flatMap fun a =>
    (js.filter fun b => rightKey a == rightKey b).map (regionLink a)

def parts (rows : Names) (js : List Job) : Parts := regions (scaffold rows js)

def onPart (ns : Names) (j : Job) : Bool := ns.contains (rowNo j)

def localJobs (ns : Names) (js : List Job) : List Job := js.filter (onPart ns)

def localLeft (rows : Names) (ns : Names) : List Clause' := (rows.filter ns.contains).map rowKey

private theorem row_key_inj : Function.Injective rowKey := by
  intro a b h
  simpa [rowKey] using h

theorem row_label {rows : Names} {js : List Job} (scope : InScope (rows.map rowKey) js)
    {j : Job} (hj : j ∈ js) : leftKey j = rowKey (rowNo j) ∧ rowNo j ∈ rows := by
  obtain ⟨i,hi,same⟩ := List.mem_map.mp (scope j hj)
  have label : rowNo j = i := by simp [rowNo,← same,rowKey]
  exact ⟨by rw [label,same],label.symm ▸ hi⟩

theorem cover_part {rows : Names} {js : List Job} {v : Nat} (live : v ∈ rows) :
    ∃ ns ∈ parts rows js,v ∈ ns :=
  region_cover (CNF.mem_vars.mpr
    ⟨rowKey v,List.mem_append_left _ (List.mem_map_of_mem live),true,List.mem_cons_self⟩)

theorem part_agrees {rows : Names} {js : List Job} {ns ms : Names} {v : Nat}
    (hns : ns ∈ parts rows js) (hms : ms ∈ parts rows js) (one : v ∈ ns) (two : v ∈ ms) : ns = ms :=
  region_agree hns hms one two

theorem share_resource_stays {rows : Names} {js : List Job} {ns : Names} {a b : Job}
    (hns : ns ∈ parts rows js) (ha : a ∈ js) (hb : b ∈ js) (same : rightKey a = rightKey b)
    (one : rowNo a ∈ ns) : rowNo b ∈ ns := by
  have row : regionLink a b ∈ scaffold rows js :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem (List.mem_filter.mpr ⟨hb,beq_iff_eq.mpr same⟩)⟩)
  have inRegion : regionLink a b ∈ CanonicalResidual.TwoTerminal.localRows (scaffold rows js) ns :=
    CanonicalResidual.TwoTerminal.mem_local.mpr ⟨row,(rowNo a,true),List.mem_cons_self,one⟩
  exact region_closed hns inRegion (l := (rowNo b,true)) (by simp [regionLink])

theorem parts_unique (rows : Names) (js : List Job) : (parts rows js).Nodup :=
  CanonicalResidual.TwoTerminal.SignedIncidence.Components.discover_nodup _

theorem local_jobs_iff {ns : Names} {js : List Job} {j : Job} :
    j ∈ localJobs ns js ↔ j ∈ js ∧ rowNo j ∈ ns := by
  simp [localJobs,onPart,List.mem_filter]

theorem local_scope {rows ns : Names} {js : List Job} (scope : InScope (rows.map rowKey) js) :
    InScope (localLeft rows ns) (localJobs ns js) := by
  intro j hj
  obtain ⟨original,inRegion⟩ := local_jobs_iff.mp hj
  obtain ⟨key,seen⟩ := row_label scope original
  rw [key]
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨seen,List.contains_iff_mem.mpr inRegion⟩)

theorem local_left_unique {rows : Names} (unique : rows.Nodup) (ns : Names) :
    (localLeft rows ns).Nodup :=
  (List.filter_sublist.nodup unique).map row_key_inj

private theorem full_count_by_rows {left : List Clause'} {ps : List Job} (unique : left.Nodup)
    (leftUnique : (ps.map leftKey).Nodup) (view : ∀ k,k ∈ ps.map leftKey ↔ k ∈ left) :
    ps.length = left.length := by
  have same : (ps.map leftKey).toFinset = left.toFinset := by
    ext k
    exact List.mem_toFinset.trans ((view k).trans List.mem_toFinset.symm)
  have count := congrArg Finset.card same
  simpa only [List.toFinset_card_of_nodup leftUnique,List.toFinset_card_of_nodup unique,List.length_map] using count

theorem local_full {rows ns : Names} {js ps : List Job} (unique : rows.Nodup)
    (scope : InScope (rows.map rowKey) js) (global : Full (rows.map rowKey) js ps) :
    Full (localLeft rows ns) (localJobs ns js) (localJobs ns ps) := by
  have sub : (localJobs ns ps).Sublist ps := List.filter_sublist
  have leftUnique := (sub.map leftKey).nodup global.leftUnique
  refine ⟨?_,leftUnique,(sub.map rightKey).nodup global.rightUnique,?_⟩
  · intro j hj
    obtain ⟨here,reg⟩ := local_jobs_iff.mp hj
    exact local_jobs_iff.mpr ⟨global.available here,reg⟩
  · apply full_count_by_rows (local_left_unique unique ns) leftUnique
    intro k
    constructor
    · rintro used
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
      obtain ⟨src,reg⟩ := local_jobs_iff.mp hj
      exact local_scope scope j (local_jobs_iff.mpr ⟨global.available src,reg⟩)
    · intro used
      obtain ⟨i,inside,rfl⟩ := List.mem_map.mp used
      obtain ⟨inRows,flag⟩ := List.mem_filter.mp inside
      obtain ⟨j,hj,key⟩ := full_uses_row (unique.map row_key_inj) scope global (List.mem_map_of_mem inRows)
      have idx : rowNo j = i := row_key_inj ((row_label scope (global.available hj)).1.symm.trans key)
      exact List.mem_map.mpr ⟨j,local_jobs_iff.mpr ⟨hj,idx.symm ▸ List.contains_iff_mem.mp flag⟩,key⟩

def stitch (rs : Parts) (picks : Names → List Job) : List Job := rs.flatMap picks

theorem stitch_full {rows : Names} {js : List Job} (unique : rows.Nodup)
    (scope : InScope (rows.map rowKey) js) {picks : Names → List Job}
    (locals : ∀ ns ∈ parts rows js,Full (localLeft rows ns) (localJobs ns js) (picks ns)) :
    Full (rows.map rowKey) js (stitch (parts rows js) picks) := by
  let zoned := parts rows js
  let output := stitch zoned picks
  have read {ns : Names} (hn : ns ∈ zoned) {j : Job} (hj : j ∈ picks ns) :
      j ∈ js ∧ rowNo j ∈ ns := local_jobs_iff.mp ((locals ns hn).available hj)
  have assemble (field : Job → Clause')
      (each : ∀ ns ∈ zoned,((picks ns).map field).Nodup)
      (share : ∀ a ∈ js,∀ b ∈ js,∀ ns ∈ zoned,∀ ms ∈ zoned,
        rowNo a ∈ ns → rowNo b ∈ ms → field a = field b → ns = ms) :
      (output.map field).Nodup := by
    unfold output stitch
    rw [List.map_flatMap]
    apply List.nodup_flatMap.mpr
    refine ⟨each,?_⟩
    apply (parts_unique rows js).imp_of_mem
    intro ns ms hn hm apart
    apply List.disjoint_left.mpr
    intro k first second
    obtain ⟨a,ha,eqA⟩ := List.mem_map.mp first
    obtain ⟨b,hb,eqB⟩ := List.mem_map.mp second
    obtain ⟨aSeen,inA⟩ := read hn ha
    obtain ⟨bSeen,inB⟩ := read hm hb
    exact apart (share a aSeen b bSeen ns hn ms hm inA inB (eqA.trans eqB.symm))
  have leftUnique := assemble leftKey (fun ns hn => (locals ns hn).leftUnique) (by
    intro a ha b hb ns hn ms hm inA inB same
    have eq := row_key_inj ((row_label scope ha).1.symm.trans (same.trans (row_label scope hb).1))
    exact part_agrees hn hm (eq ▸ inA) inB)
  have rightUnique := assemble rightKey (fun ns hn => (locals ns hn).rightUnique) (by
    intro a ha b hb ns hn ms hm inA inB same
    exact part_agrees hn hm (share_resource_stays hn ha hb same inA) inB)
  have available : output ⊆ js := by
    intro j hj
    obtain ⟨ns,hn,hit⟩ := List.mem_flatMap.mp hj
    exact (read hn hit).1
  refine ⟨available,leftUnique,rightUnique,full_count_by_rows (unique.map row_key_inj) leftUnique ?_⟩
  intro k
  constructor
  · rintro used
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
    exact scope j (available hj)
  · rintro used
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
    obtain ⟨ns,hn,belongs⟩ := cover_part (js := js) hi
    have atLeft : rowKey i ∈ localLeft rows ns :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hi,List.contains_iff_mem.mpr belongs⟩)
    obtain ⟨j,hj,key⟩ := full_uses_row (local_left_unique unique ns) (local_scope scope) (locals ns hn) atLeft
    exact List.mem_map.mpr ⟨j,List.mem_flatMap.mpr ⟨ns,hn,hj⟩,key⟩

theorem stitch_mem_iff {rows : Names} {js : List Job} {picks : Names → List Job}
    (locals : ∀ ns ∈ parts rows js, (picks ns) ⊆ localJobs ns js)
    {ns : Names} (hn : ns ∈ parts rows js) {j : Job} (near : rowNo j ∈ ns) :
    j ∈ stitch (parts rows js) picks ↔ j ∈ picks ns := by
  constructor
  · intro global
    obtain ⟨ms,hm,hit⟩ := List.mem_flatMap.mp global
    have there := (local_jobs_iff.mp (locals ms hm hit)).2
    exact (part_agrees hm hn there near) ▸ hit
  · intro inRegion
    exact List.mem_flatMap.mpr ⟨ns,hn,inRegion⟩

#print axioms share_resource_stays
#print axioms local_full
#print axioms stitch_full
#print axioms stitch_mem_iff

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions
