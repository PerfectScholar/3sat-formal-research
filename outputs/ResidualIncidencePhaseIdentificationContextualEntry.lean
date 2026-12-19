import ResidualIncidencePhaseIdentificationContextual
import ResidualIncidencePhaseIdentificationNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Contextual

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs (eligiblePair pairs)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_exact)
open SignedPropagationSubstitution (rewrite_width rewrite_length)

set_option maxRecDepth 19500
set_option maxHeartbeats 1700000

def choose (d : Rows × Sheet) : Option Bool :=
  if accepts d.1 d.2 false then some false else if accepts d.1 d.2 true then some true else none

def offer (f : Rows) (x y : Nat) : Option Rows :=
  if eligiblePair f x y then (choose (context f x y)).map (identify f x y) else none

def next (f : Rows) : Option Rows := (pairs f).findSome? (fun k => offer f k.1 k.2)

def solve (f : Rows) : Option Bool :=
  (PhaseIdentification.solve f).orElse (fun _ => (next f).bind PhaseIdentification.solve)

private theorem choose_sound {d : Rows × Sheet} {flip : Bool} (hit : choose d = some flip) :
    accepts d.1 d.2 flip = true := by
  unfold choose at hit
  split at hit
  next yes => cases hit; exact yes
  next =>
    split at hit
    next yes => cases hit; exact yes
    next => cases hit

private theorem offer_found {f g : Rows} {x y : Nat} (hit : offer f x y = some g) :
    ∃ flip, g = identify f x y flip ∧ (∀ r ∈ f,r.length ≤ 3) ∧ x ≠ y ∧ certifies f x y flip = true := by
  unfold offer at hit
  split at hit
  next openPair =>
    cases chosen : choose (context f x y) with
    | none => simp [chosen] at hit
    | some flip =>
      have eq : identify f x y flip = g := by simpa only [chosen,Option.map_some,Option.some.injEq] using hit
      have guard : ((narrow f = true ∧ x ≠ y) ∧ x ∈ f.vars) ∧ y ∈ f.vars := by
        simpa only [eligiblePair,Bool.and_eq_true_iff,List.contains_iff_mem,bne_iff_ne] using openPair
      exact ⟨flip,eq.symm,(narrow_exact _).mp guard.1.1.1,guard.1.1.2,choose_sound chosen⟩
  next => cases hit

theorem offer_exact {f g : Rows} {x y : Nat} (hit : offer f x y = some g) :
    (g ∈ ThreeSAT ↔ f ∈ ThreeSAT) ∧ g.length ≤ f.length := by
  obtain ⟨flip,rfl,width,apart,cert⟩ := offer_found hit
  refine ⟨?_,rewrite_length _ _⟩
  change ((∀ r ∈ identify f x y flip,r.length ≤ 3) ∧ (identify f x y flip).Satisfiable) ↔
    ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
  have fits : ∀ r ∈ identify f x y flip,r.length ≤ 3 := rewrite_width _ _ _ width
  rw [and_iff_right fits,and_iff_right width]
  constructor
  · rintro ⟨a,model⟩
    have known : (identify f x y flip).eval (Function.update a x (a x)) = true := by
      rwa [Function.update_eq_self]
    obtain ⟨p,q,h⟩ := (certifies_projects width apart cert a).mp ⟨a x,known⟩
    exact ⟨_,h⟩
  · rintro ⟨a,model⟩
    have known : f.eval (Function.update (Function.update a y (a y)) x (a x)) = true := by
      rwa [Function.update_eq_self,Function.update_eq_self]
    obtain ⟨p,h⟩ := (certifies_projects width apart cert a).mpr ⟨a x,a y,known⟩
    exact ⟨_,h⟩

theorem next_exact {f g : Rows} (hit : next f = some g) : (g ∈ ThreeSAT ↔ f ∈ ThreeSAT) := by
  obtain ⟨_,⟨x,y⟩,_,_,tag,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact (offer_exact tag).1

theorem keeps_verdict {f : Rows} {b : Bool} (hit : PhaseIdentification.solve f = some b) :
    solve f = some b := by simp [solve,hit]

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases earlier : PhaseIdentification.solve f with
  | some prior =>
    have eq : prior = b := by simpa [solve,earlier] using hit
    subst prior
    exact PhaseIdentification.solve_exact earlier
  | none =>
    cases moved : next f with
    | none => simp [solve,earlier,moved] at hit
    | some g =>
      have verdict : PhaseIdentification.solve g = some b := by simpa [solve,earlier,moved] using hit
      exact (PhaseIdentification.solve_exact verdict).trans (next_exact moved)

#print axioms offer_exact
#print axioms next_exact
#print axioms keeps_verdict
#print axioms solve_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Contextual
