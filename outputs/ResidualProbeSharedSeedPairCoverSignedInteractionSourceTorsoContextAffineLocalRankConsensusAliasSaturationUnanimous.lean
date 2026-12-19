import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturation
import ResidualScopeGuardUnitCore

/-! A unit on a saved scope is learned exactly when no accepted phase falsifies it. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 750000
attribute [local irreducible] ForcedBatch.forced ProjectedPins.viable

private theorem forced_of_pin {base : CNF Nat} {pins : Pins} {l : Literal Nat}
    (thin : ProjectedPins.Binary base) (used : l ∈ pins) :
    l ∈ ForcedBatch.forced (condition base pins) := by
  have live : l.1 ∈ (condition base pins).distinctVars := by
    apply CNF.mem_distinctVars.mpr
    have row : [l] ∈ condition base pins :=
      List.mem_append_right _ (List.mem_map_of_mem used)
    exact CNF.mem_vars.mpr ⟨[l],row,l.2,List.mem_cons_self⟩
  exact (CanonicalResidual.PinSummary.ExteriorScope.GuardUnits.forced_exact
    (l := l) (condition_binary thin pins) live).mpr
    (fun a ha => ((condition_exact base pins a).mp ha).2 l used)

private theorem common_iff {rows : Phases} {l : Literal Nat} (live : rows ≠ []) :
    l ∈ common rows ↔ ∀ r ∈ rows, l ∈ r := by
  refine ⟨fun h r hr => mem_common_of_mem hr h,?_⟩
  cases rows with
  | nil => exact (live rfl).elim
  | cons p rest =>
    intro h
    change l ∈ p.filter (fun k => (p :: rest).all fun r => r.contains k)
    exact List.mem_filter.mpr ⟨h _ List.mem_cons_self,List.all_eq_true.mpr
      (fun r hr => List.contains_iff_mem.mpr (h r hr))⟩

theorem unanimous_implies_learned {base : CNF Nat} {r : Report} {l : Literal Nat}
    (thin : ProjectedPins.Binary base) (live : r.2.2 ≠ [])
    (all : ∀ pins ∈ r.2.2, l ∈ pins) : l ∈ reportForced base r := by
  have ready : (r.2.2.map (fun p => ForcedBatch.forced (condition base p))) ≠ [] := by
    intro h
    cases listed : r.2.2 with
    | nil => exact live listed
    | cons s rest => simp [listed] at h
  apply (common_iff ready).mpr
  intro row hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  exact forced_of_pin thin (all p hp)

theorem on_scope_exact {b : Batch} {r : Report} {l : Literal Nat}
    (ready : Ready b) (used : r ∈ b.2) (live : r.2.2 ≠ []) (inside : l.1 ∈ r.1) :
    l ∈ reportForced b.1 r ↔ ∀ p ∈ r.2.2, l ∈ p := by
  refine ⟨?_,unanimous_implies_learned ready.1 live⟩
  intro learned p hp
  let field := ForcedBatch.forced (condition b.1 p)
  have appears : field ∈ r.2.2.map (fun q => ForcedBatch.forced (condition b.1 q)) :=
    List.mem_map_of_mem hp
  have included := mem_common_of_mem appears learned
  obtain ⟨a,ha,shape⟩ :=
    (ProjectedPins.projection_exact ready.1 r.1 p).mp (((ready.2 r used).1 p).mp ((ready.2 r used).2 hp))
  have models : (condition b.1 p).eval a = true := by
    apply (condition_exact b.1 p a).mpr
    refine ⟨ha,?_⟩
    intro v hv
    rw [shape] at hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    rfl
  have forced := ForcedBatch.rejects_sound (ForcedBatch.mem_forced.mp included).2 models
  rw [shape]
  exact List.mem_map.mpr ⟨l.1,inside,Prod.ext rfl forced⟩

theorem mem_transformed_accepting {b : Batch} {r : Report} {p : Link} {q : Pins}
    (ready : Ready b) (used : r ∈ b.2) :
    q ∈ (transform b.1 p r).2.2 ↔
      ∃ stamp ∈ r.2.2, ProjectedPins.viable (restricted b.1 p) stamp = true ∧
        stamp.map (SignedPropagationSubstitution.rename (substitution p)) = q := by
  constructor
  · intro h
    obtain ⟨s,listed,renamed⟩ := List.mem_map.mp h
    obtain ⟨survives,accepted⟩ := List.mem_filter.mp listed
    exact ⟨s,List.contains_iff_mem.mp accepted,(List.mem_filter.mp survives).2,renamed⟩
  · rintro ⟨s,accepted,kept,rfl⟩
    exact List.mem_map_of_mem (List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨(ready.2 r used).2 accepted,kept⟩,List.contains_iff_mem.mpr accepted⟩)

theorem wakes_exactly_when_no_counterphase_survives {b : Batch} {r : Report} {p : Link}
    {l : Literal Nat} (ready : Ready b) (used : r ∈ b.2) (ordered : p.2.1 < p.1)
    (live : ∃ s ∈ r.2.2, ProjectedPins.viable (restricted b.1 p) s = true)
    (inside : l.1 ∈ (transform b.1 p r).1) :
    l ∈ reportForced (merge b p).1 (transform b.1 p r) ↔
      ∀ s ∈ r.2.2, ProjectedPins.viable (restricted b.1 p) s = true →
        l ∈ s.map (SignedPropagationSubstitution.rename (substitution p)) := by
  let t := transform b.1 p r
  have seen : t ∈ (merge b p).2 := List.mem_map_of_mem used
  have someRow : t.2.2 ≠ [] := by
    obtain ⟨s,accepted,kept⟩ := live
    have there := (mem_transformed_accepting ready used).mpr ⟨s,accepted,kept,rfl⟩
    exact fun empty => List.not_mem_nil (empty ▸ there)
  rw [on_scope_exact (merge_ready ready (Nat.ne_of_lt ordered)) seen someRow inside]
  constructor
  · intro law s accepted kept
    exact law _ ((mem_transformed_accepting ready used).mpr ⟨s,accepted,kept,rfl⟩)
  · intro law q inTable
    obtain ⟨s,hs,kept,rfl⟩ := (mem_transformed_accepting ready used).mp inTable
    exact law s hs kept

theorem learned_unit_blocks_counterphase {b : Batch} {r : Report} {p : Link}
    {l : Literal Nat} {s : Pins} (ready : Ready b) (used : r ∈ b.2)
    (ordered : p.2.1 < p.1) (inside : l.1 ∈ (transform b.1 p r).1)
    (learned : l ∈ reportForced (merge b p).1 (transform b.1 p r))
    (accepted : s ∈ r.2.2) (opposes : l ∉ s.map (SignedPropagationSubstitution.rename (substitution p))) :
    ProjectedPins.viable (restricted b.1 p) s = false := by
  apply Bool.eq_false_iff.mpr
  intro kept
  exact opposes ((wakes_exactly_when_no_counterphase_survives ready used ordered
    ⟨s,accepted,kept⟩ inside).mp learned s accepted kept)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

