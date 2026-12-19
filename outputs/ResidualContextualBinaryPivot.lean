import ResidualJointPhaseHullNative
import ResidualBoundedPivotNative

/-! Keep the common binary context inside the two phases during projection. -/
namespace CanonicalResidual.ContextualBinaryPivot

open Cslib.Logic.PL
open BoundedPivot (Input localRows outsideRows phase)

def short (r : Clause Nat) : Bool := decide (r.length ≤ 2)

def frame (p : Input) : CNF Nat := (outsideRows p).filter short

def remaining (p : Input) : CNF Nat := (outsideRows p).filter (fun r => !short r)

def withFrame (p : Input) (b : Bool) : CNF Nat := frame p ++ phase p b

def phases (p : Input) : List (CNF Nat) := [withFrame p false, withFrame p true]

def summary (p : Input) : Option (CNF Nat) := JointPhaseHull.checked (phases p)

def output (p : Input) (g : CNF Nat) : CNF Nat := remaining p ++ g

theorem phases_eval (p : Input) (a : Nat → Bool) :
    (∃ f ∈ phases p, f.eval a = true) ↔ (frame p).eval a = true ∧
      ∃ b : Bool, (phase p b).eval a = true := by
  simp only [phases,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨f,rfl | rfl,good⟩
    · rw [withFrame,CNF.eval_append,Bool.and_eq_true] at good
      exact ⟨good.1,false,good.2⟩
    · rw [withFrame,CNF.eval_append,Bool.and_eq_true] at good
      exact ⟨good.1,true,good.2⟩
  · rintro ⟨base,b,good⟩
    cases b
    · exact ⟨_,Or.inl rfl,by simp [withFrame,CNF.eval_append,base,good]⟩
    · exact ⟨_,Or.inr rfl,by simp [withFrame,CNF.eval_append,base,good]⟩

theorem phases_binary {p : Input} (wide : ∀ r ∈ p.1, r.length ≤ 3) :
    ∀ f ∈ phases p, ∀ r ∈ f, r.length ≤ 2 := by
  have branch (b : Bool) : ∀ r ∈ withFrame p b, r.length ≤ 2 := by
    intro r hr
    rcases List.mem_append.mp hr with inFrame | active
    · exact of_decide_eq_true (List.mem_filter.mp inFrame).2
    · have same : PairProjection.phase (BoundedPivot.endpoints p) b b = phase p b := by
        unfold PairProjection.phase phase BoundedPivot.endpoints
        exact CNF.restrict_eq_self_of_notMem_vars (CNF.notMem_vars_restrict (localRows p) p.2 b)
      exact PairProjection.local_phase_binary (BoundedPivot.endpoints p) b b wide r (same.symm ▸ active)
  intro f hf
  simp only [phases,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact branch false
  · exact branch true

theorem summary_complete {p : Input} (wide : ∀ r ∈ p.1, r.length ≤ 3) :
    (summary p).isSome = true ↔ ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 2) ∧ ∀ a,
      g.eval a = true ↔ (frame p).eval a = true ∧ ∃ b : Bool, (phase p b).eval a = true := by
  rw [summary,JointPhaseHull.checked_iff_binary (by simp [phases] : (phases p).length ≤ 4) (phases_binary wide)]
  exact exists_congr (fun _ => and_congr_right fun _ => forall_congr' fun a => iff_congr Iff.rfl (phases_eval p a))

theorem summary_shape {p : Input} {g : CNF Nat} (h : summary p = some g) :
    ∀ r ∈ g, r.length ≤ 2 := fun r hr =>
  JointPhaseHull.hull_binary r ((JointPhaseHull.checked_sublist h).subset hr)

theorem output_exact {p : Input} {g : CNF Nat} (h : summary p = some g) (a : Nat → Bool) :
    (output p g).eval a = true ↔ ∃ b : Bool, p.1.eval (Function.update a p.2 b) = true := by
  rw [← BoundedPivot.output_exact p a]
  simp only [output,CNF.eval_append,Bool.and_eq_true,JointPhaseHull.checked_exact h,
    phases_eval,BoundedPivot.output,BoundedPivot.summary_eval,phase,CNF.eval_restrict]
  have split := PairProjection.eval_filter_split (outsideRows p) short a
  exact ⟨fun ⟨rest,base,localModel⟩ => ⟨split.mpr ⟨base,rest⟩,localModel⟩,
    fun ⟨outer,localModel⟩ => ⟨(split.mp outer).2,(split.mp outer).1,localModel⟩⟩

private theorem remaining_row {p : Input} {r : Clause Nat} (hr : r ∈ remaining p) :
    r ∈ p.1 ∧ r ∈ outsideRows p ∧ 2 < r.length := by
  obtain ⟨outside,h⟩ := List.mem_filter.mp hr
  exact ⟨(List.mem_filter.mp outside).1,outside,by simpa [short] using h⟩

private theorem phase_literal {p : Input} {b : Bool} {l : Literal Nat} (hl : l ∈ (phase p b).flatten) :
    l ∈ p.1.flatten ∧ l.1 ≠ p.2 := by
  obtain ⟨row,hr,seen⟩ := List.mem_flatten.mp hl
  obtain ⟨orig,used,_,trimmed⟩ := CNF.mem_restrict.mp hr
  have old : l ∈ orig := by rw [← trimmed] at seen; exact (List.mem_filter.mp seen).1
  refine ⟨List.mem_flatten.mpr ⟨orig,(List.mem_filter.mp used).1,old⟩,fun same => ?_⟩
  have present : l.1 ∈ (phase p b).vars := CNF.mem_vars.mpr ⟨row,hr,l.2,seen⟩
  rw [same] at present
  exact CNF.notMem_vars_restrict (localRows p) p.2 b present

private theorem outside_literal {p : Input} {r : Clause Nat} {l : Literal Nat}
    (hr : r ∈ outsideRows p) (hl : l ∈ r) : l ∈ p.1.flatten ∧ l.1 ≠ p.2 :=
  ⟨List.mem_flatten.mpr ⟨r,(List.mem_filter.mp hr).1,hl⟩,
    fun same => BoundedPivot.outside_notMem p (same ▸ CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)⟩

theorem vocabulary_literals {p : Input} {l : Literal Nat}
    (hl : l ∈ JointPhaseHull.vocabulary (phases p)) : l ∈ p.1.flatten ∧ l.1 ≠ p.2 := by
  obtain ⟨f,hf,seen⟩ := JointPhaseHull.vocabulary_spec.mp hl
  have branch (b : Bool) (used : l ∈ (withFrame p b).flatten) : l ∈ p.1.flatten ∧ l.1 ≠ p.2 := by
    rw [withFrame,List.flatten_append,List.mem_append] at used
    rcases used with left | right
    · obtain ⟨r,hr,inside⟩ := List.mem_flatten.mp left
      exact outside_literal (List.mem_filter.mp hr).1 inside
    · exact phase_literal right
  simp only [phases,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact branch false seen
  · exact branch true seen

theorem output_literals {p : Input} {g : CNF Nat} (h : summary p = some g) {l : Literal Nat}
    (hl : l ∈ (output p g).flatten) : l ∈ p.1.flatten ∧ l.1 ≠ p.2 := by
  obtain ⟨r,used,seen⟩ := List.mem_flatten.mp hl
  rcases List.mem_append.mp used with old | new
  · exact outside_literal (remaining_row old).2.1 seen
  · exact vocabulary_literals (JointPhaseHull.hull_literals ((JointPhaseHull.checked_sublist h).subset new) seen)

theorem summary_count {p : Input} {g : CNF Nat} (h : summary p = some g) {ls : List (Literal Nat)}
    (labels : p.1.flatten ⊆ ls) : g.length ≤ 1 + ls.length + ls.length ^ 2 := by
  have kept := (JointPhaseHull.checked_sublist h).length_le.trans
    ((List.filter_sublist (p := JointPhaseHull.common (phases p))).length_le)
  rw [JointPhaseHull.candidates_length] at kept
  have count : (JointPhaseHull.vocabulary (phases p)).length ≤ ls.length :=
    (List.nodup_dedup _).length_le_of_subset (fun l hl => labels (vocabulary_literals hl).1)
  exact kept.trans (Nat.add_le_add (Nat.add_le_add_left count 1) (Nat.pow_le_pow_left count 2))

theorem output_long {p : Input} {g : CNF Nat} (h : summary p = some g) :
    ((output p g).filter (fun r => !short r)).Sublist (p.1.filter (fun r => !short r)) := by
  have nil : g.filter (fun r => !short r) = [] := List.filter_eq_nil_iff.mpr (fun r hr => by
    simp [short,summary_shape h r hr])
  rw [output,List.filter_append,nil,List.append_nil]
  apply List.Sublist.trans (List.filter_sublist : (_ : CNF Nat).Sublist (remaining p))
  exact (List.filter_sublist : (outsideRows p).Sublist p.1).filter _

end CanonicalResidual.ContextualBinaryPivot

#print axioms CanonicalResidual.ContextualBinaryPivot.summary_complete
#print axioms CanonicalResidual.ContextualBinaryPivot.output_exact
