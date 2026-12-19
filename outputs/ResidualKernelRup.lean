import Mathlib.Data.List.Basic
import Std.Sat.CNF.Sat

/-! Pure-list RUP with a soundness proof, so a local certificate can be
evaluated by the kernel without a compiled hash table. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.KernelRup

abbrev Lit := Nat × Bool
abbrev Row := List Lit

def TrueOn (a : Nat → Bool) (l : Lit) : Prop := a l.1 = l.2

def Holds (a : Nat → Bool) (row : Row) : Prop := ∃ l ∈ row, TrueOn a l

def Fits (a : Nat → Bool) (facts : Row) : Prop := ∀ l ∈ facts, TrueOn a l

def opposite (l : Lit) : Lit := (l.1,!l.2)

def remaining (facts row : Row) : Row :=
  (row.filter fun l => !facts.contains (opposite l)).eraseDups

def propagate (facts : Row) : List Row → Bool
  | [] => false
  | row :: rest =>
    match remaining facts row with
    | [] => true
    | [pivot] => propagate (pivot :: facts) rest
    | _ => false

def check (target : Row) (hints : List Row) : Bool :=
  propagate (target.map opposite) hints

private theorem remaining_holds {a : Nat → Bool} {facts row : Row}
    (agrees : Fits a facts) (satisfied : Holds a row) : Holds a (remaining facts row) := by
  obtain ⟨l,seen,on⟩ := satisfied
  refine ⟨l,List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨seen,?_⟩),on⟩
  have absent : opposite l ∉ facts := by
    intro used
    have off := agrees _ used
    have impossible : l.2 = !l.2 := on.symm.trans off
    exact (by decide : ∀ b : Bool, b ≠ !b) _ impossible
  simp [absent]

theorem propagate_conflict {a : Nat → Bool} {facts : Row} {hints : List Row}
    (passes : propagate facts hints = true) (agrees : Fits a facts)
    (satisfied : ∀ row ∈ hints, Holds a row) : False := by
  induction hints generalizing facts with
  | nil => simp [propagate] at passes
  | cons row rest ih =>
    have possible := remaining_holds agrees (satisfied row List.mem_cons_self)
    rcases form : remaining facts row with _ | ⟨pivot,tail⟩
    · rw [form] at possible
      obtain ⟨l,impossible,_⟩ := possible
      exact List.not_mem_nil impossible
    · cases tail with
      | nil =>
        have pivotOn : TrueOn a pivot := by
          rw [form] at possible
          obtain ⟨l,seen,on⟩ := possible
          exact List.mem_singleton.mp seen ▸ on
        have newFacts : Fits a (pivot :: facts) := by
          intro l used
          rcases List.mem_cons.mp used with rfl | earlier
          · exact pivotOn
          · exact agrees l earlier
        exact ih (by simpa only [propagate,form] using passes) newFacts
          (fun later seen => satisfied later (List.mem_cons_of_mem _ seen))
      | cons another tail =>
        simp [propagate,form] at passes

theorem sound {a : Nat → Bool} {target : Row} {hints : List Row}
    (passes : check target hints = true) (satisfied : ∀ row ∈ hints, Holds a row) :
    Holds a target := by
  classical
  by_contra missing
  have init : Fits a (target.map opposite) := by
    intro l listed
    obtain ⟨p,seen,rfl⟩ := List.mem_map.mp listed
    exact Bool.eq_not_of_ne (fun on => missing ⟨p,seen,on⟩)
  exact propagate_conflict passes init satisfied

theorem holds_literals_iff {a : Nat → Bool} {c : Std.Sat.CNF.Clause Nat} :
    Holds a c.literals ↔ c.Sat a := by
  rw [Std.Sat.CNF.Clause.sat_iff_exists_mem_eq]
  simp [Holds,TrueOn,Std.Sat.CNF.Clause.mem_literals_iff]

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.KernelRup

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.KernelRup.sound
