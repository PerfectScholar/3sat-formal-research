import ResidualPureSweep
import ResidualBinaryLookaheadBarrier
import AutarkyPadding

/-! Isolated pure clauses disappear, but signed padding lifts all pinned phases. -/
namespace CanonicalResidual.PureSweep

open Cslib.Logic.PL

private theorem renamed_lit_lower {f : CNF Nat} {r : Clause Nat}
    (hr : r ∈ f.relabel (· + 6)) {l : Literal Nat} (hl : l ∈ r) : 6 ≤ l.1 := by
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp hl
  change 6 ≤ old.1 + 6
  omega

theorem sweep_old_padding (f : CNF Nat) :
    sweep (BinaryLookahead.protect f) = sweep (f.relabel (· + 6)) := by
  let left : Clause Nat := [(0,true),(1,true),(2,true)]
  let right : Clause Nat := [(3,true),(4,true),(5,true)]
  let body := f.relabel (· + 6)
  let g := BinaryLookahead.protect f
  have raw : g = [left,right] ++ body := rfl
  have absent (v : Nat) (low : v < 6) : occurs g (v,false) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨r,hr,lit⟩ := (occurs_iff ..).mp yes
    rw [raw] at hr
    rcases List.mem_append.mp hr with added | src
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at added
      rcases added with rfl | rfl <;> simp [left,right] at lit
    · have high : 6 ≤ v := renamed_lit_lower src lit
      omega
  have gone (r : Clause Nat) (v : Nat) (low : v < 6) (used : (v,true) ∈ r) : keep g r = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have opposite : occurs g (v,false) = true := List.all_eq_true.mp yes _ used
    simp [absent v low] at opposite
  have clear : ([left,right] : CNF Nat).filter (keep g) = [] := by
    simp [gone left 0 (by decide) (by simp [left]),gone right 3 (by decide) (by simp [right])]
  have retained (r : Clause Nat) (hr : r ∈ body) : keep g r = keep body r := by
    have literals (l : Literal Nat) (hl : l ∈ r) : occurs g (l.1,!l.2) = occurs body (l.1,!l.2) := by
      have high := renamed_lit_lower hr hl
      apply Bool.eq_iff_iff.mpr
      simp only [occurs_iff,raw]
      constructor
      · rintro ⟨row,used,lit⟩
        rcases List.mem_append.mp used with extra | source
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at extra
          rcases extra with rfl | rfl <;> simp [left,right] at lit <;> omega
        · exact ⟨row,source,lit⟩
      · rintro ⟨row,used,lit⟩
        exact ⟨row,List.mem_append_right _ used,lit⟩
    apply Bool.eq_iff_iff.mpr
    simp only [keep,List.all_eq_true]
    exact ⟨fun yes l hl => (literals l hl).symm.trans (yes l hl),
      fun yes l hl => (literals l hl).trans (yes l hl)⟩
  change g.filter (keep g) = body.filter (keep body)
  have partition := congrArg (List.filter (keep g)) raw
  rw [partition,List.filter_append,clear,List.nil_append]
  exact List.filter_congr retained

open ScopePadding BinaryLookahead

/-- Even after one padded coordinate is fixed arbitrarily, a satisfiable
phase has a nonbinary protected relation. -/
theorem padded_phase_nonclosed (k : Nat) {f : CNF Nat} {v : Nat} {b : Bool}
    (sat : (pin (autarkyPad k (protect f)) v b).Satisfiable) :
    ¬BoundaryStates.MajorityClosed (fun x => (pin (autarkyPad k (protect f)) v b).eval x = true) := by
  obtain ⟨a,model⟩ := sat
  let g := protect f
  let cap := autarkyCap k
  let w := v - fenceSize cap
  let s := a (renamed cap w)
  have aPin := (pin_eval ..).mp model
  have source : (pin g w s).Satisfiable := ⟨a ∘ renamed cap,
    (pin_eval ..).mpr ⟨rfl,autarkyPad_projects k g a aPin.2⟩⟩
  let liftModel (x : Nat → Bool) := liftPinned k x v b
  have projects (x : Nat → Bool) : liftModel x ∘ renamed cap = x := liftPinned_projects k x v b
  have lifted (x : Nat → Bool) (hx : (pin g w s).eval x = true) :
      (pin (autarkyPad k g) v b).eval (liftModel x) = true := by
    obtain ⟨hit,src⟩ := (pin_eval ..).mp hx
    apply (pin_eval ..).mpr
    constructor
    · apply liftPinned_value
      by_cases aux : v < fenceSize cap
      · exact Or.inl aux
      · apply Or.inr
        have where_ : renamed cap w = v := by unfold renamed w; omega
        have bit : s = b := by change a (renamed cap w) = b; rw [where_]; exact aPin.1
        exact hit.trans bit
    · exact autarkyPad_liftPinned k g x v b src
  intro closed
  apply protected_phase_nonclosed source
  intro x y z hx hy hz
  let middle (u : Nat) := BoundaryStates.majority (x u) (y u) (z u)
  let paddedMiddle (u : Nat) :=
    BoundaryStates.majority (liftModel x u) (liftModel y u) (liftModel z u)
  have result : (pin (autarkyPad k g) v b).eval paddedMiddle = true :=
    closed (liftModel x) (liftModel y) (liftModel z) (lifted x hx) (lifted y hy) (lifted z hz)
  have same : paddedMiddle ∘ renamed cap = middle := by
    funext u
    change BoundaryStates.majority ((liftModel x ∘ renamed cap) u)
      ((liftModel y ∘ renamed cap) u) ((liftModel z ∘ renamed cap) u) = middle u
    rw [projects,projects,projects]
  apply (pin_eval ..).mpr
  refine ⟨BoundaryStates.majorityFirstSecond _ _ _ _ ((pin_eval ..).mp hx).1 ((pin_eval ..).mp hy).1,?_⟩
  change g.eval middle = true
  rw [← same]
  exact autarkyPad_projects k g paddedMiddle ((pin_eval ..).mp result).2

end CanonicalResidual.PureSweep

#print axioms CanonicalResidual.PureSweep.sweep_old_padding
#print axioms CanonicalResidual.PureSweep.padded_phase_nonclosed
