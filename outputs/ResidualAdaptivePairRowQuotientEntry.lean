import ResidualAdaptivePairRowQuotient

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient

open Cslib.Logic.PL Cslib.Complexity
open BinaryTorsoPath.TwoCut (Pins Query Bits admits regions)
open TwoTerminal (Names outsideRows mem_outside)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 2100000
attribute [local irreducible] Peel.code PinnedBinary.solve narrow

theorem one_class {f : Rows} {r : Clause'} (nonempty : f ≠ [])
    (shape : ∀ s ∈ f,s.Perm r ∨ s.Perm (flip r)) : quotient f = [canonical r] := by
  have keyEq (s : Clause') (hs : s ∈ f) : canonical s = canonical r :=
    (shape s hs).elim canonical_congr (fun common => (canonical_congr common).trans (canonical_flip r))
  obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil f nonempty
  have present : canonical r ∈ quotient f :=
    keyEq s hs ▸ List.mem_dedup.mpr (List.mem_map_of_mem (f := canonical) hs)
  apply List.Perm.eq_singleton
  apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (by simp)).mpr
  intro x
  constructor
  · intro used
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    exact List.mem_singleton.mpr (keyEq y hy)
  · intro chosen
    rw [List.mem_singleton.mp chosen]
    exact present

def small (f : Rows) : Rows := f.filter fun r => decide (r.length ≤ 2)
def large (f : Rows) : Rows := f.filter fun r => !decide (r.length ≤ 2)
def clusteredCode (f : Rows) : Rows := small f ++ Peel.code (quotient (large f))

theorem clustered_width (f : Rows) : ∀ r ∈ clusteredCode f,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact decide_eq_true_eq.mp (List.mem_filter.mp h).2
  · exact Peel.code_width _ _ h

theorem clustered_sound {f : Rows} {a : Nat → Bool} (h : (clusteredCode f).eval a = true) :
    f.eval a = true := by
  have both := Bool.and_eq_true_iff.mp (show
    ((small f).eval a && (Peel.code (quotient (large f))).eval a) = true by
    simpa only [clusteredCode,CNF.eval_append] using h)
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  by_cases short : r.length ≤ 2
  · exact (CNF.eval_eq_true_iff ..).mp both.1 r (List.mem_filter.mpr ⟨hr,decide_eq_true_eq.mpr short⟩)
  · have inLarge : r ∈ large f := List.mem_filter.mpr ⟨hr,by simp [short]⟩
    have keyIn : canonical r ∈ quotient (large f) := List.mem_dedup.mpr (List.mem_map_of_mem inLarge)
    have good := Peel.row_code_models (Peel.Fixed.code_rows.mp both.2 _ keyIn)
    exact ((canonical_nae a r).mp good).1

def prepared (q : Query) : Prepared := (q.2,clusteredCode (inside q),contact q)

def supported (b : List Bits) (q : Query) : Bool :=
  let data := prepared q
  b.all (tryPhase data) || PinnedBinary.supported b q

theorem better_phase_sound {q : Query} {b : Bits} (ne : q.2.1 ≠ q.2.2)
    (yes : tryPhase (prepared q) b = true) : admits q b :=
  try_prepared_sound ne (clustered_width _) (fun _ => clustered_sound) yes

def selected (q : Query) : List Names :=
  let phases := admitted q
  (regions q).filter fun s => supported phases (TwoTerminal.localRows q.1 s,q.2)

def cut (q : Query) : Rows := outsideRows q.1 (selected q).flatten

theorem keeps_old_regions (q : Query) : PinnedBinary.selected q ⊆ selected q := by
  intro s hs
  obtain ⟨region,old⟩ := List.mem_filter.mp hs
  exact List.mem_filter.mpr ⟨region,Bool.or_eq_true_iff.mpr (.inr old)⟩

theorem certified {q : Query} {s : Names} (ne : q.2.1 ≠ q.2.2) (used : s ∈ selected q) :
    Under (BinaryTorsoPath.TwoCut.guard q) q.1 s := by
  obtain ⟨region,now⟩ := List.mem_filter.mp used
  apply region_under region
  intro a guardOK
  have allowed : (a q.2.1,a q.2.2) ∈ admitted q :=
    List.mem_filter.mpr ⟨TwoTerminal.bits_complete ..,shared_guard_model guardOK⟩
  rcases Bool.or_eq_true_iff.mp now with now | prior
  · exact better_phase_sound ne (List.all_eq_true.mp now _ allowed)
  · exact PinnedBinary.try_sound ne (List.all_eq_true.mp prior _ allowed)

theorem cut_exact {q : Query} (ne : q.2.1 ≠ q.2.2) (a : Nat → Bool) :
    (cut q).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ (selected q).flatten,b v = a v) ∧ q.1.eval b = true :=
  outside_selected_exact (fun _ h => (List.mem_filter.mp h).1) (fun _ h => certified ne h) a

theorem cut_sat {q : Query} (ne : q.2.1 ≠ q.2.2) : (cut q).Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,_,model⟩ := (cut_exact ne a).mp h
    exact ⟨b,model⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(cut_exact ne a).mpr ⟨a,fun _ _ => rfl,h⟩⟩

def tryCut (f : Rows) (p : Pins) : Option Bool :=
  if p.1 = p.2 then none else
    let g := cut (f,p)
    if g.length < f.length then PinnedBinary.solve g else none

def attempt (f : Rows) : Option Bool := (BinaryTorsoPath.TwoCut.candidates f).findSome? (tryCut f)

def solve (f : Rows) : Option Bool :=
  if narrow f then (attempt f).orElse (fun _ => PinnedBinary.solve f) else PinnedBinary.solve f

theorem tryCut_exact {f : Rows} {p : Pins} {b : Bool}
    (width : ∀ r ∈ f,r.length ≤ 3) (h : tryCut f p = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold tryCut at h
  split at h
  · cases h
  · rename_i ne
    dsimp only at h
    split at h
    · have localWidth (r : Clause') (hr : r ∈ cut (f,p)) : r.length ≤ 3 :=
        width r (mem_outside.mp hr).1
      refine (PinnedBinary.solve_exact h).trans ?_
      change ((∀ r ∈ cut (f,p), r.length ≤ 3) ∧ (cut (f,p)).Satisfiable) ↔
        ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
      rw [and_iff_right localWidth,and_iff_right width]
      exact cut_sat ne
    · cases h

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  by_cases width : narrow f = true
  · cases h : attempt f with
    | none =>
      exact PinnedBinary.solve_exact (by simpa only [solve,ite_eq_left width,h,Option.orElse_none] using hit)
    | some c =>
      have hc : some c = some b := by simpa only [solve,ite_eq_left width,h,Option.orElse_some] using hit
      obtain ⟨_,p,_,_,yes,_⟩ := List.findSome?_eq_some_iff.mp h
      exact tryCut_exact ((narrow_exact f).mp width) (yes.trans hc)
  · exact PinnedBinary.solve_exact (by simpa only [solve,ite_eq_right width] using hit)

theorem solve_retains {f : Rows} {b : Bool} (old : PinnedBinary.solve f = some b) : solve f = some b := by
  by_cases width : narrow f = true
  · cases h : attempt f with
    | none => simpa only [solve,ite_eq_left width,h,Option.orElse_none] using old
    | some c =>
      have now : solve f = some c := by simp only [solve,ite_eq_left width,h,Option.orElse_some]
      have same : c = b := Bool.eq_iff_iff.mpr ((solve_exact now).trans (PinnedBinary.solve_exact old).symm)
      exact same ▸ now
  · simpa only [solve,ite_eq_right width] using old

#print axioms one_class
#print axioms clustered_sound
#print axioms better_phase_sound
#print axioms keeps_old_regions
#print axioms cut_exact
#print axioms solve_exact
#print axioms solve_retains

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient
