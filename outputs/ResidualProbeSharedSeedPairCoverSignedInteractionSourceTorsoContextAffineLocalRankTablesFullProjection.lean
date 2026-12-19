import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankTablesObserveCongruence

/-! Exact tables on scopes whose assignments all extend to the binary exterior. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 450000
attribute [local irreducible] ProjectedPins.viable observe

def allStamps : Names → Phases
  | [] => [[]]
  | v :: vs => ProjectedPins.children v (allStamps vs)

private theorem stamp_child {v : Nat} {rows : Phases} {p : Pins}
    (used : p ∈ ProjectedPins.children v rows) : ∃ bit tail, tail ∈ rows ∧ p = (v,bit) :: tail := by
  rcases List.mem_append.mp used with left | right
  · obtain ⟨tail,seen,rfl⟩ := List.mem_map.mp left
    exact ⟨false,tail,seen,rfl⟩
  · obtain ⟨tail,seen,rfl⟩ := List.mem_map.mp right
    exact ⟨true,tail,seen,rfl⟩

theorem allStamps_shape {ports : Names} (uniq : ports.Nodup) {p : Pins} (used : p ∈ allStamps ports) :
    ∃ a : Nat → Bool, p = stamp ports a := by
  induction ports generalizing p with
  | nil =>
    have eq : p = [] := List.mem_singleton.mp used
    exact ⟨fun _ => false,eq⟩
  | cons v vs ih =>
    obtain ⟨absent,next⟩ := List.nodup_cons.mp uniq
    obtain ⟨bit,tail,ht,rfl⟩ := stamp_child used
    obtain ⟨a,rfl⟩ := ih next ht
    let new (w : Nat) := if w = v then bit else a w
    refine ⟨new,?_⟩
    change (v,bit) :: stamp vs a = (v,new v) :: stamp vs new
    congr 1
    · simp [new]
    · unfold stamp
      refine List.map_congr_left ?_
      intro x hx
      have apart : x ≠ v := fun h => absent (h ▸ hx)
      simp [new,apart]

theorem full_projection {base : CNF Nat} {ports : Names}
    (thin : ProjectedPins.Binary base) (uniq : ports.Nodup)
    (ext : ∀ a : Nat → Bool, ∃ w, base.eval w = true ∧ ∀ v ∈ ports, w v = a v) :
    ProjectedPins.projection base ports = allStamps ports := by
  induction ports with
  | nil =>
    obtain ⟨w,known,_⟩ := ext (fun _ => false)
    have live : ProjectedPins.viable base [] = true :=
      (ProjectedPins.viable_exact thin []).mpr ⟨w,known,by simp⟩
    simp [ProjectedPins.projection,ProjectedPins.seed,allStamps,live]
  | cons v vs ih =>
    have suffix : ProjectedPins.projection base vs = allStamps vs := ih (List.nodup_cons.mp uniq).2 (by
      intro a
      obtain ⟨w,model,agrees⟩ := ext a
      exact ⟨w,model,fun x hx => agrees x (List.mem_cons_of_mem _ hx)⟩)
    rw [ProjectedPins.projection,ProjectedPins.next,suffix,allStamps]
    apply List.filter_eq_self.mpr
    intro p hp
    obtain ⟨a,shape⟩ := allStamps_shape uniq hp
    obtain ⟨w,model,agrees⟩ := ext a
    apply (ProjectedPins.viable_exact thin p).mpr
    refine ⟨w,model,?_⟩
    intro l used
    rw [shape] at used
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used
    exact agrees x hx

theorem allStamps_count (ports : Names) : (allStamps ports).length = 2^ports.length := by
  induction ports with
  | nil => rfl
  | cons v vs ih =>
    simp only [allStamps,ProjectedPins.children,List.length_append,List.length_map,List.length_cons,ih,pow_succ]
    omega

theorem full_projection_declines {base : CNF Nat} {ports : Names} {cap : Nat}
    (thin : ProjectedPins.Binary base) (uniq : ports.Nodup)
    (ext : ∀ a : Nat → Bool, ∃ w, base.eval w = true ∧ ∀ v ∈ ports, w v = a v)
    (insufficient : cap < 2^ports.length) : ProjectedPins.run (base,cap) ports = none := by
  rw [ProjectedPins.run_exact thin,full_projection thin uniq ext,ProjectedPins.fit,allStamps_count]
  exact ite_eq_right (Nat.not_le.mpr insufficient)

theorem observe_rows_of_extension {k cap : Nat} {base : CNF Nat} {s : Mixed} {ports : Names}
    {r : Report} {listed : Phases} {keep : Pins → Bool}
    (thin : ProjectedPins.Binary base) (localThin : ProjectedPins.Binary s.2)
    (observed : observe k cap base s ports = some r)
    (projection : ProjectedPins.projection base ports = listed)
    (characterizes : ∀ a, base.eval a = true → (keep (stamp ports a) = true ↔ Extends s ports a)) :
    r = (ports,listed,listed.filter keep) := by
  have data := observe_data observed
  have feasible : r.2.1 = listed := by
    have result := (observe_ready observed thin).1
    rwa [data.1,projection] at result
  refine Prod.ext data.1 (Prod.ext feasible ?_)
  rw [observe_accepts_filter observed,feasible]
  apply List.filter_congr
  intro row used
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,←positives_iff (phases := r.2.1) (feasible.symm ▸ used),←data.2.2.2]
  rw [←projection] at used
  obtain ⟨a,baseModel,shape⟩ := (ProjectedPins.projection_exact thin ports row).mp used
  have decision : stamp ports a ∈ r.2.2 ↔ Extends s ports a := by
    simpa only [data.1] using observe_exact observed thin localThin baseModel
  change row = stamp ports a at shape
  rw [shape,decision,characterizes _ baseModel]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables
