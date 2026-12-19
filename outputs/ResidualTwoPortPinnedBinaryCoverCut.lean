import ResidualTwoPortPinnedBinaryCover

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary

open Cslib.Logic.PL Cslib.Complexity
open BinaryTorsoPath.TwoCut (Pins Bits Query assignment regions)
open TwoTerminal (Names outsideRows mem_local mem_outside)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 2200000
attribute [local irreducible] prepared tryPhase TwoPort.solve narrow

def admitted (q : Query) : List Bits :=
  let guard := BinaryTorsoPath.TwoCut.guard q
  TwoTerminal.bits.filter fun b => guard.eval (assignment q.2 b)

def supported (b : List Bits) (q : Query) : Bool :=
  let data := prepared q
  b.all (tryPhase data)

def selected (q : Query) : List Names :=
  let phases := admitted q
  (regions q).filter fun s => supported phases (TwoTerminal.localRows q.1 s,q.2)

def cut (q : Query) : Rows := outsideRows q.1 (selected q).flatten

theorem selected_under {q : Query} {s : Names} (ne : q.2.1 ≠ q.2.2) (h : s ∈ selected q) :
    Under (BinaryTorsoPath.TwoCut.guard q) q.1 s := by
  obtain ⟨region,recognition⟩ := List.mem_filter.mp h
  apply region_under region
  intro a guardOK
  have permitted : (a q.2.1,a q.2.2) ∈ admitted q :=
    List.mem_filter.mpr ⟨TwoTerminal.bits_complete ..,shared_guard_model guardOK⟩
  exact try_sound ne (List.all_eq_true.mp recognition _ permitted)

theorem old_regions_retained {q : Query} (width : ∀ r ∈ q.1,r.length ≤ 3) :
    TwoPort.selected q ⊆ selected q := by
  intro s h
  obtain ⟨region,allowed⟩ := List.mem_filter.mp h
  rw [guardParities_exact] at allowed
  refine List.mem_filter.mpr ⟨region,List.all_eq_true.mpr ?_⟩
  intro b used
  have keep := (List.mem_filter.mp used).2
  exact try_covers_old (fun r hr => width r (mem_local.mp hr).1) (acceptsAt_sound allowed keep)

theorem cut_exact {q : Query} (ne : q.2.1 ≠ q.2.2) (a : Nat → Bool) :
    (cut q).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ (selected q).flatten,b v = a v) ∧ q.1.eval b = true :=
  outside_selected_exact (fun _ h => (List.mem_filter.mp h).1) (fun _ h => selected_under ne h) a

theorem cut_sat {q : Query} (ne : q.2.1 ≠ q.2.2) : (cut q).Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,_,model⟩ := (cut_exact ne a).mp h
    exact ⟨b,model⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(cut_exact ne a).mpr ⟨a,fun _ _ => rfl,h⟩⟩

def offer (f : Rows) (p : Pins) : Option Rows :=
  if p.1 = p.2 then none else
    let g := cut (f,p)
    if g.length < f.length then some g else none

def best (f : Rows) : Option Rows := (BinaryTorsoPath.TwoCut.candidates f).findSome? (offer f)

def solve (f : Rows) : Option Bool :=
  if narrow f then (best f).elim (TwoPort.solve f) (fun g => (TwoPort.solve g).orElse (fun _ => TwoPort.solve f))
  else TwoPort.solve f

theorem offer_image {f g : Rows} {p : Pins} (h : offer f p = some g) : p.1 ≠ p.2 ∧ cut (f,p) = g := by
  unfold offer at h
  split at h
  · cases h
  · rename_i ne
    dsimp only at h
    split at h
    · exact ⟨ne,Option.some.inj h⟩
    · cases h

theorem best_exact {f g : Rows} (h : best f = some g) : g ⊆ f ∧ (g.Satisfiable ↔ f.Satisfiable) := by
  obtain ⟨_,p,_,_,hit,_⟩ := List.findSome?_eq_some_iff.mp h
  obtain ⟨ne,eq⟩ := offer_image hit
  rw [← eq]
  exact ⟨fun _ used => (mem_outside.mp used).1,cut_sat ne⟩

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  by_cases width : narrow f = true
  · cases h : best f with
    | none => exact TwoPort.solve_exact (by simpa only [solve,ite_eq_left width,h,Option.elim_none] using hit)
    | some g =>
      cases final : TwoPort.solve g with
      | none =>
        exact TwoPort.solve_exact (by simpa only [solve,ite_eq_left width,h,Option.elim_some,final,
          Option.orElse_none] using hit)
      | some c =>
        have outcome : some c = some b := by
          simpa only [solve,ite_eq_left width,h,Option.elim_some,final,Option.orElse_some] using hit
        have rhs : TwoPort.solve g = some b := final.trans outcome
        obtain ⟨sub,truth⟩ := best_exact h
        have small := (narrow_exact _).mp width
        have smallG : ∀ r ∈ g,r.length ≤ 3 := fun r hr => small r (sub hr)
        exact (TwoPort.solve_exact rhs).trans (by
          change ((∀ r ∈ g,r.length ≤ 3) ∧ g.Satisfiable) ↔ ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
          rwa [and_iff_right smallG,and_iff_right small])
  · exact TwoPort.solve_exact (by simpa only [solve,ite_eq_right width] using hit)

theorem solve_retains {f : Rows} {b : Bool} (old : TwoPort.solve f = some b) :
    solve f = some b := by
  by_cases width : narrow f = true
  · cases h : best f with
    | none => simpa only [solve,ite_eq_left width,h,Option.elim_none] using old
    | some g =>
      cases final : TwoPort.solve g with
      | none => simpa only [solve,ite_eq_left width,h,Option.elim_some,final,Option.orElse_none] using old
      | some c =>
        have now : solve f = some c := by
          simp only [solve,ite_eq_left width,h,Option.elim_some,final,Option.orElse_some]
        have same : c = b := Bool.eq_iff_iff.mpr ((solve_exact now).trans (TwoPort.solve_exact old).symm)
        exact same ▸ now
  · simpa only [solve,ite_eq_right width] using old

#print axioms selected_under
#print axioms old_regions_retained
#print axioms cut_exact
#print axioms best_exact
#print axioms solve_exact
#print axioms solve_retains

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary
