import ResidualIncidencePhaseIdentificationDirectedReachabilityPlan

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Reachability

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (pivots narrow narrow_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 1750000

def outgoing (f : Rows) (names : List Nat) (x : Nat) : List Rule :=
  names.flatMap fun y => (anyCandidate f x y).toList

def discover (f : Rows) : List Nat × List Rule :=
  let names := pivots f
  (names,names.flatMap (outgoing f names))

def schedule (f : Rows) : List Rule :=
  let d := discover f
  forest d.1 d.2

def batch (f : Rows) : Rows := Directed.rewrite (schedule f) f

def solve (f : Rows) : Option Bool :=
  (Directed.solve f).orElse fun _ => if narrow f then Contextual.solve (batch f) else none

private theorem key_mem {f : Rows} {x : Nat} : x ∈ (discover f).1 ↔ x ∈ f.vars := by
  simp [discover,pivots]

theorem discover_exact {f : Rows} {e : Rule} : e ∈ (discover f).2 ↔ anyCandidate f e.1 e.2.1 = some e := by
  constructor
  · intro used
    obtain ⟨x,_,candidate⟩ := List.mem_flatMap.mp used
    obtain ⟨y,_,picked⟩ := List.mem_flatMap.mp candidate
    have hit : anyCandidate f x y = some e := by simpa using picked
    obtain ⟨left,right,_,_,_,_⟩ := anyCandidate_spec hit
    simpa only [left,right] using hit
  · intro hit
    obtain ⟨_,_,_,_,liveX,liveY⟩ := anyCandidate_spec hit
    exact List.mem_flatMap.mpr ⟨e.1,key_mem.mpr liveX,
      List.mem_flatMap.mpr ⟨e.2.1,key_mem.mpr liveY,by simp [hit]⟩⟩

theorem discover_scope (f : Rows) : InScope (discover f).1 (discover f).2 := by
  intro e used
  obtain ⟨_,_,_,_,left,right⟩ := anyCandidate_spec (discover_exact.mp used)
  exact ⟨key_mem.mpr left,key_mem.mpr right⟩

private theorem keys_distinct (f : Rows) : (discover f).1.Nodup := List.nodup_dedup _

theorem schedule_size (f : Rows) : (discover f).1.length =
    (roots (discover f).1 (discover f).2).length + (schedule f).length :=
  (forest_spec (keys_distinct f) (discover_scope f)).2.2.2

theorem schedule_maximum {f : Rows} {other : List Rule}
    (within : other ⊆ (discover f).2) (apart : ∀ e ∈ other,e.1 ≠ e.2.1)
    (order : other.Pairwise (fun l r => l.1 ≠ r.2.1)) :
    (targets other).toFinset.card ≤ (schedule f).length :=
  forest_maximum (keys_distinct f) (discover_scope f) within apart order

theorem batch_projects (f : Rows) (a : Nat → Bool) :
    (batch f).eval a = true ↔
      ∃ b,f.eval b = true ∧ ∀ v,v ∉ targets (schedule f) → b v = a v := by
  have status := forest_spec (keys_distinct f) (discover_scope f)
  refine Directed.rewrite_projects (fun e he => (status.1 e he).2) (fun e he => ?_) status.2.1 a
  exact (anyCandidate_spec (discover_exact.mp (status.1 e he).1)).2.2.2.1

theorem batch_width {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ batch f,r.length ≤ 3 :=
  fun r hr => SignedPropagationSubstitution.rewrite_width _ _ _ width r (List.mem_dedup.mp hr)

private theorem batch_exact {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) : batch f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  change ((∀ r ∈ batch f,r.length ≤ 3) ∧ (batch f).Satisfiable) ↔
    ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
  rw [and_iff_right (batch_width width),and_iff_right width]
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,h,_⟩ := (batch_projects f a).mp model
    exact ⟨b,h⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(batch_projects f a).mpr ⟨a,model,fun _ _ => rfl⟩⟩

theorem keeps_verdict {f : Rows} {b : Bool} (hit : Directed.solve f = some b) :
    solve f = some b := by simp [solve,hit]

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases old : Directed.solve f with
  | some value =>
    have same : value = b := by simpa [solve,old] using hit
    exact same ▸ Directed.solve_exact old
  | none =>
    by_cases width : narrow f = true
    · have next : Contextual.solve (batch f) = some b := by simpa [solve,old,width] using hit
      exact (Contextual.solve_exact next).trans (batch_exact ((narrow_exact _).mp width))
    · simp [solve,old,width] at hit

#print axioms discover_exact
#print axioms schedule_size
#print axioms schedule_maximum
#print axioms batch_projects
#print axioms keeps_verdict
#print axioms solve_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.Reachability
