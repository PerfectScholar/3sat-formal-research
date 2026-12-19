import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsCompiler

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (pivots narrow narrow_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 1800000

def admissible (s : Index) : Bool := (s.2.1 != s.1) && (s.2.2 != s.1) && (s.2.1 != s.2.2)

def pick (f : Rows) (known : List Report) (s : Index) : Option Word :=
  if admissible s then
    let required := masks known s
    words.find? fun w => fits required w && fitsWidth f (s,w)
  else none

def offer (f : Rows) (known : List Report) (s : Index) : Option Rows :=
  (pick f known s).map fun w => rewrite f (s,w)

def triples (names : List Nat) : List Index :=
  names.flatMap fun y => names.flatMap fun x => names.map fun z => (y,x,z)

def next (f : Rows) : Option Rows :=
  let known := reports f
  (triples (pivots f)).findSome? (offer f known)

def solve (f : Rows) : Option Bool :=
  (CriticalRows.solve f).orElse fun _ => if narrow f then (next f).bind CriticalRows.solve else none

theorem pick_exact {f : Rows} {s : Index} :
    (pick f (reports f) s).isSome = true ↔
      admissible s = true ∧ ∃ w,fits (masks (reports f) s) w = true ∧ fitsWidth f (s,w) = true := by
  unfold pick
  by_cases allow : admissible s = true
  · simp only [allow,ite_true,true_and]
    cases found : words.find? (fun w => fits (masks (reports f) s) w && fitsWidth f (s,w)) with
    | none =>
      simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
      rintro ⟨w,good,width⟩
      exact (List.find?_eq_none.mp found w (all_words w)) (Bool.and_eq_true_iff.mpr ⟨good,width⟩)
    | some w =>
      simp only [Option.isSome_some,true_iff]
      exact ⟨w,Bool.and_eq_true_iff.mp (List.find?_some (p := fun a : Word => fits (masks (reports f) s) a && fitsWidth f (s,a)) found)⟩
  · simp [allow]

theorem pick_sound {f : Rows} {s : Index} {w : Word} (hit : pick f (reports f) s = some w) :
    admissible s = true ∧ fits (masks (reports f) s) w = true ∧ fitsWidth f (s,w) = true := by
  unfold pick at hit
  split at hit
  · next good => exact ⟨good,Bool.and_eq_true_iff.mp (List.find?_some (p := fun a : Word => fits (masks (reports f) s) a && fitsWidth f (s,a)) hit)⟩
  · cases hit

theorem offer_projects {f g : Rows} {s : Index} (hit : offer f (reports f) s = some g)
    (a : Nat → Bool) : g.eval a = true ↔ ∃ b, f.eval (Function.update a s.1 b) = true := by
  cases selected : pick f (reports f) s with
  | none => simp [offer,selected] at hit
  | some w =>
    have eq : rewrite f (s,w) = g := by simpa [offer,selected] using hit
    obtain ⟨shape,ready,_⟩ := pick_sound selected
    obtain ⟨⟨xx,zz⟩,_⟩ : (s.2.1 ≠ s.1 ∧ s.2.2 ≠ s.1) ∧ s.2.1 ≠ s.2.2 := by
      simpa only [admissible,Bool.and_eq_true_iff,bne_iff_ne] using shape
    rw [← eq]
    exact rewrite_projects xx zz (fits_safe ready) a

theorem offer_removes {f g : Rows} {s : Index} (hit : offer f (reports f) s = some g) :
    s.1 ∉ g.vars ∧ ∀ r ∈ g,r.length ≤ 3 := by
  cases selected : pick f (reports f) s with
  | none => simp [offer,selected] at hit
  | some w =>
    have eq : rewrite f (s,w) = g := by simpa [offer,selected] using hit
    obtain ⟨shape,_,width⟩ := pick_sound selected
    have good : (s.2.1 ≠ s.1 ∧ s.2.2 ≠ s.1) ∧ s.2.1 ≠ s.2.2 := by
      simpa only [admissible,Bool.and_eq_true_iff,bne_iff_ne] using shape
    rw [← eq]
    exact ⟨rewrite_removes good.1.1 good.1.2,(width_exact f (s,w)).mp width⟩

theorem next_exact {f g : Rows} (width : ∀ r ∈ f,r.length ≤ 3) (found : next f = some g) :
    g ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  obtain ⟨_,s,_,_,hit,_⟩ := List.findSome?_eq_some_iff.mp found
  change ((∀ r ∈ g,r.length ≤ 3) ∧ g.Satisfiable) ↔
    ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
  rw [and_iff_right (offer_removes hit).2,and_iff_right width]
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,good⟩ := (offer_projects hit a).mp model
    exact ⟨_,good⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(offer_projects hit a).mpr ⟨a s.1,by simpa only [Function.update_eq_self] using model⟩⟩

theorem keeps_verdict {f : Rows} {b : Bool} (hit : CriticalRows.solve f = some b) :
    solve f = some b := by simp [solve,hit]

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases old : CriticalRows.solve f with
  | some value =>
    have same : value = b := by simpa [solve,old] using hit
    exact same ▸ CriticalRows.solve_exact old
  | none =>
    by_cases width : narrow f = true
    · cases moved : next f with
      | none => simp [solve,old,width,moved] at hit
      | some g =>
        have answer : CriticalRows.solve g = some b := by simpa [solve,old,width,moved] using hit
        exact (CriticalRows.solve_exact answer).trans (next_exact ((narrow_exact _).mp width) moved)
    · simp [solve,old,width] at hit

#print axioms pick_exact
#print axioms offer_projects
#print axioms offer_removes
#print axioms keeps_verdict
#print axioms solve_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors
