import ResidualCoveredPhaseInterface
import ResidualJointPivotNative
import ResidualJointPivotBinaryPhase

namespace CanonicalResidual.PinSummary.ExteriorScope.CoveredPairProjection

open Cslib.Logic.PL
open PairProjection (Input phase outsideRows)
open CoveredPhaseInterface (coveredBy narrow)

set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

def arms (p : Input) : List (CNF Nat) := JointPivot.prune (JointPivot.pool p)

def frame (p : Input) : CNF Nat := (outsideRows p).filter ContextualBinaryPivot.short
def remaining (p : Input) : CNF Nat := (outsideRows p).filter (fun r => !ContextualBinaryPivot.short r)

def framed (p : Input) : List (CNF Nat) := (arms p).map (fun f => frame p ++ f)

def absorbing (fs : List (CNF Nat)) (g : CNF Nat) : Bool :=
  narrow g && fs.all (fun f => coveredBy f g)

def absorber (fs : List (CNF Nat)) : Option (CNF Nat) := fs.find? (absorbing fs)

def fast (p : Input) : Option (CNF Nat) := (absorber (arms p)).map (outsideRows p ++ ·)

def semantic (p : Input) : Option (CNF Nat) :=
  (JointPhaseHull.checked (framed p)).map (remaining p ++ ·)

def probe (p : Input) : Option (CNF Nat) := (fast p).orElse (fun _ => semantic p)

def Projected (p : Input) (a : Nat → Bool) : Prop :=
  ∃ w : Nat → Bool, (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → w v = a v) ∧ p.1.eval w = true

theorem arms_exact (p : Input) (a : Nat → Bool) :
    (∃ f ∈ arms p,f.eval a = true) ↔ (PairProjection.localProjection p).eval a = true :=
  (JointPivot.prune_eval _ a).trans (JointPivot.pool_eval p a)

theorem arms_card (p : Input) : (arms p).length ≤ 4 :=
  (JointPivot.prune_length _).trans (by rfl)

theorem framed_exact (p : Input) (a : Nat → Bool) :
    (∃ f ∈ framed p,f.eval a = true) ↔
    (frame p).eval a = true ∧ (PairProjection.localProjection p).eval a = true := by
  rw [← arms_exact]
  constructor
  · rintro ⟨f,hf,yes⟩
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    rw [CNF.eval_append,Bool.and_eq_true] at yes
    exact ⟨yes.1,g,hg,yes.2⟩
  · rintro ⟨outer,g,hg,localOK⟩
    refine ⟨frame p ++ g,List.mem_map_of_mem hg,?_⟩
    simp [CNF.eval_append,outer,localOK]

private theorem arm_mem {p : Input} {f : CNF Nat} (h : f ∈ arms p) :
    ∃ x y : Bool, f = phase p x y := by
  have used := JointPivot.prune_subset (JointPivot.pool p) h
  simp only [JointPivot.pool,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl
  · exact ⟨false,false,rfl⟩
  · exact ⟨false,true,rfl⟩
  · exact ⟨true,false,rfl⟩
  · exact ⟨true,true,rfl⟩

theorem framed_binary {p : Input} (wide : ∀ r ∈ p.1,r.length ≤ 3) :
    ∀ f ∈ framed p,∀ r ∈ f,r.length ≤ 2 := by
  intro f hf r hr
  obtain ⟨g,used,rfl⟩ := List.mem_map.mp hf
  rcases List.mem_append.mp hr with fromFrame | fromArm
  · exact of_decide_eq_true (List.mem_filter.mp fromFrame).2
  · obtain ⟨x,y,rfl⟩ := arm_mem used
    exact PairProjection.local_phase_binary p x y wide r fromArm

theorem absorber_exact {fs : List (CNF Nat)} {g : CNF Nat} (hit : absorber fs = some g) :
    g ∈ fs ∧ (∀ r ∈ g,r.length ≤ 2) ∧ ∀ a : Nat → Bool,
      g.eval a = true ↔ ∃ f ∈ fs,f.eval a = true := by
  have used := List.mem_of_find?_eq_some hit
  have ready := List.find?_some (p := absorbing fs) hit
  simp only [absorbing,Bool.and_eq_true] at ready
  refine ⟨used,fun r hr => of_decide_eq_true (List.all_eq_true.mp ready.1 r hr),?_⟩
  intro a
  exact ⟨fun yes => ⟨g,used,yes⟩,
    fun ⟨f,hf,yes⟩ => CoveredPhaseInterface.coveredBy_sound (List.all_eq_true.mp ready.2 f hf) yes⟩

private theorem phase_labels {p : Input} {x y : Bool} {l : Literal Nat} (seen : l ∈ (phase p x y).flatten) :
    l ∈ p.1.flatten ∧ l.1 ≠ p.2.1 ∧ l.1 ≠ p.2.2 := by
  obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp seen
  obtain ⟨s,hs,_,last⟩ := CNF.mem_restrict.mp hr
  obtain ⟨t,ht,_,first⟩ := CNF.mem_restrict.mp hs
  have mid : l ∈ s := by
    have h := hl
    rw [← last] at h
    exact (List.mem_filter.mp h).1
  have old : l ∈ t := by
    have h := mid
    rw [← first] at h
    exact (List.mem_filter.mp h).1
  refine ⟨List.mem_flatten.mpr ⟨t,(List.mem_filter.mp ht).1,old⟩,?_,?_⟩
  · intro eq
    have present := CNF.mem_vars.mpr ⟨s,hs,l.2,mid⟩
    rw [eq] at present
    exact CNF.notMem_vars_restrict (PairProjection.localRows p) p.2.1 x present
  · intro eq
    have present : l.1 ∈ (phase p x y).vars := CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩
    rw [eq] at present
    exact CNF.notMem_vars_restrict ((PairProjection.localRows p).restrict p.2.1 x) p.2.2 y present

private theorem outside_labels {p : Input} {r : Clause Nat} {l : Literal Nat}
    (hr : r ∈ outsideRows p) (hl : l ∈ r) :
    l ∈ p.1.flatten ∧ l.1 ≠ p.2.1 ∧ l.1 ≠ p.2.2 := by
  obtain ⟨old,off⟩ := List.mem_filter.mp hr
  have absent : PairProjection.touches p.2 r ≠ true := by simpa using off
  refine ⟨List.mem_flatten.mpr ⟨r,old,hl⟩,?_,?_⟩
  · exact fun eq => absent (List.any_eq_true.mpr ⟨l,hl,by simp [eq]⟩)
  · exact fun eq => absent (List.any_eq_true.mpr ⟨l,hl,by simp [eq]⟩)

private theorem arm_labels {p : Input} {g : CNF Nat} {l : Literal Nat}
    (used : g ∈ arms p) (seen : l ∈ g.flatten) :
    l ∈ p.1.flatten ∧ l.1 ≠ p.2.1 ∧ l.1 ≠ p.2.2 := by
  obtain ⟨x,y,rfl⟩ := arm_mem used
  exact phase_labels seen

def Output (p : Input) (g : CNF Nat) : Prop :=
  (∀ a : Nat → Bool,g.eval a = true ↔ Projected p a) ∧
  (∀ l ∈ g.flatten,l ∈ p.1.flatten ∧ l.1 ≠ p.2.1 ∧ l.1 ≠ p.2.2) ∧
  (∀ r ∈ g,r ∈ outsideRows p ∨ r.length ≤ 2)

theorem fast_exact {p : Input} {g : CNF Nat} (hit : fast p = some g) : Output p g := by
  obtain ⟨h,offer,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨used,thin,exact_⟩ := absorber_exact offer
  refine ⟨?_,?_,fun r hr => (List.mem_append.mp hr).imp id (thin r)⟩
  · intro a
    unfold Projected
    rw [← PairProjection.project_exact p a]
    simp only [PairProjection.project,CNF.eval_append,Bool.and_eq_true,exact_,arms_exact]
  · intro l hl
    rw [List.flatten_append,List.mem_append] at hl
    rcases hl with old | new
    · obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp old
      exact outside_labels hr hl
    · exact arm_labels used new

theorem semantic_exact {p : Input} {g : CNF Nat} (hit : semantic p = some g) : Output p g := by
  obtain ⟨f,checked,rfl⟩ := Option.map_eq_some_iff.mp hit
  refine ⟨?_,?_,?_⟩
  · intro a
    unfold Projected
    rw [← PairProjection.project_exact p a]
    simp only [PairProjection.project,CNF.eval_append,Bool.and_eq_true,JointPhaseHull.checked_exact checked,
      framed_exact]
    have split := PairProjection.eval_filter_split (outsideRows p) ContextualBinaryPivot.short a
    unfold frame remaining
    tauto
  · intro l hl
    rw [List.flatten_append,List.mem_append] at hl
    rcases hl with old | new
    · obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp old
      exact outside_labels (List.mem_filter.mp hr).1 hl
    · obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp new
      have relevant := JointPhaseHull.hull_literals ((JointPhaseHull.checked_sublist checked).subset hr) hl
      obtain ⟨m,hm,hl⟩ := JointPhaseHull.vocabulary_spec.mp relevant
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
      rw [List.flatten_append,List.mem_append] at hl
      rcases hl with old | phase
      · obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp old
        exact outside_labels (List.mem_filter.mp hr).1 hl
      · exact arm_labels hc phase
  · intro r hr
    exact (List.mem_append.mp hr).imp (fun old => (List.mem_filter.mp old).1)
      (fun new => JointPhaseHull.hull_binary r ((JointPhaseHull.checked_sublist checked).subset new))

theorem probe_exact {p : Input} {g : CNF Nat} (hit : probe p = some g) : Output p g := by
  cases f : fast p with
  | none => exact semantic_exact (by simpa [probe,f] using hit)
  | some h => exact fast_exact (by simpa [probe,f] using hit)

theorem semantic_complete {p : Input} (wide : ∀ r ∈ p.1,r.length ≤ 3) :
    (semantic p).isSome = true ↔ ∃ g : CNF Nat, (∀ r ∈ g,r.length ≤ 2) ∧
      ∀ a,(g.eval a = true ↔
        (frame p).eval a = true ∧ (PairProjection.localProjection p).eval a = true) := by
  rw [semantic,Option.isSome_map]
  exact (JointPhaseHull.checked_iff_binary
    (by simpa [framed] using arms_card p) (framed_binary wide)).trans
    (exists_congr (fun g => and_congr_right (fun _ =>
      forall_congr' (fun a => iff_congr Iff.rfl (framed_exact p a)))))

theorem binary_output {p : Input} {g : CNF Nat} (hit : probe p = some g)
    (thin : ∀ r ∈ outsideRows p,r.length ≤ 2) : ∀ r ∈ g,r.length ≤ 2 :=
  fun r hr => ((probe_exact hit).2.2 r hr).elim (thin r) id

end CanonicalResidual.PinSummary.ExteriorScope.CoveredPairProjection
