import ResidualFanoOverlapOppositePairNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.OppositePair.Closure

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open Feedback (Base)
open Feedback.Cofactor.Saturation (model_of_subset)

set_option maxHeartbeats 1900000

abbrev Offer := Located × Split
abbrev State := List Offer
abbrev Workspace := CNF Nat × State

def options (p : Located) : State := (splits p.1).map (p,·)

def inventory (ps : List Located) : State := ps.flatMap options

def setup (q : Base) : Workspace := (frame q,inventory q.2)

def facts (state : State) : CNF Nat := state.flatMap fun e => reduced e.1.2 e.2

def current (q : CNF Nat × State) : CNF Nat := q.1 ++ facts q.2

def admits (q : GuardImplicationTable.Oracle × Offer) : Bool :=
  opposite (q.1,q.2.2.1,q.2.2.2.1)

def step (w : Workspace) (s : State) : State :=
  let oracle := GuardImplicationTable.build (HornHull.binaryPart (current (w.1,s)))
  w.2.filter fun e => s.contains e || admits (oracle,e)

def reached (w : Workspace) (n : Nat) : State := (step w)^[n] []

def close (w : Workspace) : State := reached w w.2.length

theorem inventory_mem {ps : List Located} {e : Offer} :
    e ∈ inventory ps ↔ e.1 ∈ ps ∧ e.2 ∈ splits e.1.1 := by
  constructor
  · intro h
    obtain ⟨p,hp,seen⟩ := List.mem_flatMap.mp h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp seen
    exact ⟨hp,hs⟩
  · rintro ⟨hp,hs⟩
    exact List.mem_flatMap.mpr ⟨e.1,hp,List.mem_map.mpr ⟨e.2,hs,rfl⟩⟩

theorem inventory_length (ps : List Located) : (inventory ps).length = 6 * ps.length := by
  induction ps with
  | nil => simp [inventory]
  | cons p ps ih =>
    change ((options p) ++ inventory ps).length = _
    rw [List.length_append,ih]
    have shape : (options p).length = 6 := by simp [options,splits]
    rw [shape,List.length_cons,Nat.mul_add]
    omega

theorem reduced_width {g : Nat} {s : Split} {r : Clause Nat} (h : r ∈ reduced g s) : r.length ≤ 2 := by
  rcases List.mem_append.mp h with left | right <;>
    simp only [pairRows,List.mem_cons,List.not_mem_nil,or_false] at *
  · rcases left with rfl | rfl <;> exact Nat.le_refl 2
  · rcases right with rfl | rfl <;> exact Nat.le_refl 2

theorem facts_width {s : State} {r : Clause Nat} (used : r ∈ facts s) : r.length ≤ 2 := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp used
  exact reduced_width h

theorem current_mono {f : CNF Nat} {s t : State} (inc : s ⊆ t) : current (f,s) ⊆ current (f,t) := by
  intro r seen
  rcases List.mem_append.mp seen with base | emitted
  · exact List.mem_append_left _ base
  · obtain ⟨e,he,hr⟩ := List.mem_flatMap.mp emitted
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,inc he,hr⟩)

theorem admits_exact {f : CNF Nat} (e : Offer) :
    admits (GuardImplicationTable.build (HornHull.binaryPart f),e) = true ↔
      ∀ a, (HornHull.binaryPart f).eval a = true → a e.2.1 ≠ a e.2.2.1 :=
  opposite_exact (Obstruction.binary_width f) e.2.1 e.2.2.1

theorem binary_mono {f g : CNF Nat} (incl : f ⊆ g) :
    HornHull.binaryPart f ⊆ HornHull.binaryPart g := by
  intro r mem
  obtain ⟨used,short⟩ := List.mem_filter.mp mem
  exact List.mem_filter.mpr ⟨incl used,short⟩

theorem step_mem {w : Workspace} {s : State} {e : Offer} :
    e ∈ step w s ↔ e ∈ w.2 ∧ (e ∈ s ∨
      admits (GuardImplicationTable.build (HornHull.binaryPart (current (w.1,s))),e) = true) := by
  simp only [step,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem]

theorem step_bounded (w : Workspace) (s : State) : (step w s).Sublist w.2 :=
  List.filter_sublist

theorem step_grows {w : Workspace} {s : State} (inside : s.Sublist w.2) : s.Sublist (step w s) := by
  let test (e : Offer) := s.contains e ||
    admits (GuardImplicationTable.build (HornHull.binaryPart (current (w.1,s))),e)
  have kept : s.filter test = s := List.filter_eq_self.mpr (fun e h => by simp [test,h])
  have grown := inside.filter test
  rw [kept] at grown
  exact grown

theorem step_mono {w : Workspace} {s t : State} (incl : s ⊆ t) : step w s ⊆ step w t := by
  intro e held
  obtain ⟨key,old | admitted⟩ := step_mem.mp held
  · exact step_mem.mpr ⟨key,Or.inl (incl old)⟩
  · refine step_mem.mpr ⟨key,Or.inr ((admits_exact e).mpr ?_)⟩
    intro a model
    exact (admits_exact e).mp admitted a
      (model_of_subset (binary_mono (current_mono (f := w.1) incl)) model)

theorem reached_succ (w : Workspace) (n : Nat) : reached w (n+1) = step w (reached w n) :=
  Function.iterate_succ_apply' ..

theorem reached_bounded (w : Workspace) (n : Nat) : (reached w n).Sublist w.2 := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n => rw [reached_succ]; exact step_bounded ..

theorem reached_next (w : Workspace) (n : Nat) : (reached w n).Sublist (reached w (n+1)) := by
  rw [reached_succ]
  exact step_grows (reached_bounded w n)

private theorem fixed_with_room (w : Workspace) (n : Nat) (s : State) (inside : s.Sublist w.2)
    (enough : w.2.length ≤ s.length + n) : step w ((step w)^[n] s) = (step w)^[n] s := by
  induction n generalizing s with
  | zero =>
    apply ((step_grows inside).eq_of_length_le ?_).symm
    exact (step_bounded w s).length_le.trans (by simpa using enough)
  | succ n ih =>
    by_cases fixed : step w s = s
    · simpa only [Function.iterate_fixed fixed] using fixed
    · have strict : s.length < (step w s).length :=
        Nat.lt_of_not_ge (fun le => fixed ((step_grows inside).eq_of_length_le le).symm)
      rw [Function.iterate_succ_apply]
      exact ih _ (step_bounded ..) (by omega)

theorem close_fixed (w : Workspace) : step w (close w) = close w :=
  fixed_with_room w _ [] (List.nil_sublist _) (by simp)

theorem reached_least {w : Workspace} {s : State} (fixed : step w s = s) (n : Nat) :
    reached w n ⊆ s := by
  induction n with
  | zero => exact List.nil_subset _
  | succ n ih => rw [reached_succ,← fixed]; exact step_mono ih

theorem close_least {w : Workspace} {s : State} (fixed : step w s = s) : close w ⊆ s :=
  reached_least fixed _

theorem reached_verified (w : Workspace) (n : Nat) {a : Nat → Bool}
    (model : (current (w.1,reached w n)).eval a = true) {e : Offer} (known : e ∈ reached w n) :
    a e.2.1 ≠ a e.2.2.1 := by
  induction n with
  | zero => exact (List.not_mem_nil known).elim
  | succ n ih =>
    have prev : (current (w.1,reached w n)).eval a = true :=
      model_of_subset (current_mono (reached_next w n).subset) model
    rw [reached_succ] at known
    rcases (step_mem.mp known).2 with old | new
    · exact ih prev old
    · have binary : (HornHull.binaryPart (current (w.1,reached w n))).eval a = true :=
        model_of_subset (fun _ h => (List.mem_filter.mp h).1) prev
      exact (admits_exact e).mp new a binary

theorem accepted_implies_rows {q : Base} {a : Nat → Bool} (n : Nat)
    (frameModel : (frame q).eval a = true)
    (packets : ∀ p ∈ q.2,(Projection.packet p.1).eval a = true) :
    (facts (reached (setup q) n)).eval a = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [reached_succ]
    apply (CNF.eval_flatMap_eq_true_iff ..).mpr
    intro e known
    obtain ⟨offer,old | new⟩ := step_mem.mp known
    · exact (CNF.eval_flatMap_eq_true_iff ..).mp ih e old
    · obtain ⟨seen,order⟩ := inventory_mem.mp offer
      obtain ⟨same,ports⟩ := frame_has_tie frameModel seen
      have full : (current ((setup q).1,reached (setup q) n)).eval a = true := by
        change (frame q ++ facts (reached (setup q) n)).eval a = true
        simp only [CNF.eval_append,Bool.and_eq_true]
        exact ⟨frameModel,ih⟩
      have narrow : (HornHull.binaryPart (current ((setup q).1,reached (setup q) n))).eval a = true :=
        model_of_subset (fun _ h => (List.mem_filter.mp h).1) full
      exact (replacement_exact order same ports ((admits_exact e).mp new a narrow)).mpr
        (packets _ seen)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.OppositePair.Closure
