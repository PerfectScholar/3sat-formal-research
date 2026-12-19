import ResidualIncidencePhaseIdentificationDirectedCriticalRowsCache

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (pivots narrow narrow_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 1900000

def candidate (f : Rows) (known : List Report) (x y : Nat) : Option Rule :=
  if x = y then none else
    if approves known (x,y,false) then some (x,y,false)
    else if approves known (x,y,true) then some (x,y,true)
    else Directed.anyCandidate f x y

def outgoing (f : Rows) (names : List Nat) (known : List Report) (x : Nat) : List Rule :=
  names.flatMap fun y => (candidate f known x y).toList

def discover (f : Rows) : List Nat × List Rule :=
  let names := pivots f
  let known := reports f
  (names,names.flatMap (outgoing f names known))

def schedule (f : Rows) : List Rule :=
  let q := discover f
  Reachability.forest q.1 q.2

def batch (f : Rows) : Rows := Directed.rewrite (schedule f) f

def solve (f : Rows) : Option Bool :=
  (Reachability.solve f).orElse fun _ => if narrow f then Contextual.solve (batch f) else none

private theorem candidate_spec {f : Rows} {x y : Nat} {e : Rule}
    (result : candidate f (reports f) x y = some e) : e.1 = x ∧ e.2.1 = y ∧ Safe f e := by
  unfold candidate at result
  split at result
  · cases result
  · split at result
    · next trueCase => cases result; exact ⟨rfl,rfl,approval_safe trueCase⟩
    · split at result
      · next trueCase => cases result; exact ⟨rfl,rfl,approval_safe trueCase⟩
      · obtain ⟨hx,hy,_,good,_,_⟩ := Directed.anyCandidate_spec result
        exact ⟨hx,hy,good⟩

private theorem found {f : Rows} {e : Rule} (inside : e ∈ (discover f).2) :
    e.1 ∈ (discover f).1 ∧ e.2.1 ∈ (discover f).1 ∧ Safe f e := by
  obtain ⟨x,hx,q⟩ := List.mem_flatMap.mp inside
  obtain ⟨y,hy,picked⟩ := List.mem_flatMap.mp q
  have result : candidate f (reports f) x y = some e := by simpa using picked
  obtain ⟨l,r,h⟩ := candidate_spec result
  exact ⟨l.symm ▸ hx,r.symm ▸ hy,h⟩

theorem arc_kept {f : Rows} {x y : Nat}
    (old : Reachability.Arc (Reachability.discover f).2 x y) :
    Reachability.Arc (discover f).2 x y := by
  obtain ⟨e,used,rfl,rfl⟩ := old
  have valid := Reachability.discover_exact.mp used
  obtain ⟨_,_,apart,_,hx,hy⟩ := Directed.anyCandidate_spec valid
  have existsRule : ∃ r, candidate f (reports f) e.1 e.2.1 = some r := by
    unfold candidate
    rw [ite_eq_right apart]
    split
    · exact ⟨_,rfl⟩
    · split
      · exact ⟨_,rfl⟩
      · exact ⟨e,valid⟩
  obtain ⟨r,picked⟩ := existsRule
  have edge : r ∈ (discover f).2 := List.mem_flatMap.mpr
    ⟨e.1,by simpa [discover,pivots] using hx,
      List.mem_flatMap.mpr ⟨e.2.1,by simpa [discover,pivots] using hy,by simp [picked]⟩⟩
  exact ⟨r,edge,(candidate_spec picked).1,(candidate_spec picked).2.1⟩

private theorem scope (f : Rows) : Reachability.InScope (discover f).1 (discover f).2 :=
  fun _ h => ⟨(found h).1,(found h).2.1⟩

theorem batch_projects (f : Rows) (a : Nat → Bool) :
    (batch f).eval a = true ↔
      ∃ b,f.eval b = true ∧ ∀ v,v ∉ targets (schedule f) → b v = a v := by
  have status := Reachability.forest_spec
    (show (discover f).1.Nodup from List.nodup_dedup _) (scope f)
  exact Directed.rewrite_projects (fun e he => (status.1 e he).2)
    (fun e he => (found (status.1 e he).1).2.2) status.2.1 a

private theorem batch_exact {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) :
    batch f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  have fits : ∀ r ∈ batch f,r.length ≤ 3 :=
    fun r hr => SignedPropagationSubstitution.rewrite_width _ _ _ width r (List.mem_dedup.mp hr)
  change ((∀ r ∈ batch f,r.length ≤ 3) ∧ (batch f).Satisfiable) ↔
    ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
  rw [and_iff_right fits,and_iff_right width]
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,h,_⟩ := (batch_projects f a).mp model
    exact ⟨b,h⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(batch_projects f a).mpr ⟨a,model,fun _ _ => rfl⟩⟩

theorem keeps_verdict {f : Rows} {b : Bool} (hit : Reachability.solve f = some b) :
    solve f = some b := by simp [solve,hit]

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases old : Reachability.solve f with
  | some value =>
    have same : value = b := by simpa [solve,old] using hit
    exact same ▸ Reachability.solve_exact old
  | none =>
    by_cases width : narrow f = true
    · have next : Contextual.solve (batch f) = some b := by simpa [solve,old,width] using hit
      exact (Contextual.solve_exact next).trans (batch_exact ((narrow_exact _).mp width))
    · simp [solve,old,width] at hit

#print axioms arc_kept
#print axioms batch_projects
#print axioms keeps_verdict
#print axioms solve_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows
