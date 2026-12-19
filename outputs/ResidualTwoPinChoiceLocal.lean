import ResidualConditionalPartitionExteriorReserve
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT
import Mathlib.Data.List.Enum

/-! A copy requires its source exactly when both selectors are true.
A local completion may accept any two pins when the source is satisfiable. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

inductive Slot where
  | left | right
  | orig (v : Nat)
  | head (i : Nat)
  | tail (i : Nat)
  deriving DecidableEq

def read (r : Clause Nat) (i : Nat) : Literal Nat := r.getD i (0,false)

def wire (l : Literal Nat) : Literal Slot := (.orig l.1,l.2)

def gadget (r : Clause Nat) (i : Nat) : CNF Slot :=
  [[(.left,false),(.right,false),(.head i,true)],
    [(.head i,false),wire (read r 0),(.tail i,true)],
    [(.tail i,false),wire (read r 1),wire (read r 2)]]

def localRows (f : CNF Nat) : CNF Slot := f.zipIdx.flatMap fun p => gadget p.1 p.2

def localAssignment (p q : Bool) (x h t : Nat → Bool) : Slot → Bool
  | .left => p
  | .right => q
  | .orig v => x v
  | .head i => h i
  | .tail i => t i

theorem localRows_eval (f : CNF Nat) (m : Slot → Bool) : (localRows f).eval m = true ↔
    ∀ i : Fin f.length, (gadget f[i] i).eval m = true := by
  simp only [localRows,CNF.eval_eq_true_iff,List.mem_flatMap]
  have flatten : (∀ c, (∃ p ∈ f.zipIdx, c ∈ gadget p.1 p.2) → Clause.eval m c = true) ↔
      ∀ p ∈ f.zipIdx,∀ c ∈ gadget p.1 p.2, Clause.eval m c = true := by
    constructor
    · exact fun all p hp c hc => all c ⟨p,hp,hc⟩
    · rintro all c ⟨p,hp,hc⟩
      exact all p hp c hc
  rw [flatten,List.forall_mem_zipIdx']
  exact ⟨fun all i => all i i.isLt,fun all i hi => all ⟨i,hi⟩⟩

theorem gadget_eval (r : Clause Nat) (i : Nat) (p q : Bool) (x h t : Nat → Bool) :
    (gadget r i).eval (localAssignment p q x h t) = true ↔
      ((!p || !q || h i) = true) ∧
        ((!h i || (read r 0).eval x || t i) = true) ∧
        ((!t i || (read r 1).eval x || (read r 2).eval x) = true) := by
  simp [gadget,CNF.eval_cons,Clause.eval_cons,Literal.eval,wire,localAssignment,
    Bool.and_eq_true,Bool.or_assoc]

theorem read_clause_eval {r : Clause Nat} (narrow : r.IsExactThreeDistinct) (x : Nat → Bool) :
    r.eval x = ((read r 0).eval x || (read r 1).eval x || (read r 2).eval x) := by
  obtain ⟨a,b,c,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp narrow
  simp [read,Clause.eval_cons,Bool.or_assoc]

theorem suffix_distinct {r : Clause Nat} (narrow : r.IsExactThreeDistinct) :
    (read r 1).1 ≠ (read r 2).1 := by
  obtain ⟨a,b,c,rfl,_,_,diff⟩ := Clause.isExactThreeDistinct_iff.mp narrow
  exact diff

theorem active_local_exact {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {x h t : Nat → Bool} (hit : (localRows f).eval (localAssignment true true x h t) = true) :
    f.eval x = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have got := (gadget_eval _ _ _ _ _ _ _).mp ((localRows_eval f _).mp hit ⟨i,hi⟩)
  simp only [Bool.not_true,Bool.false_or] at got
  rw [read_clause_eval (shape _ (List.getElem_mem hi))]
  rcases got with ⟨headTrue,mid,tail⟩
  rw [headTrue,Bool.not_true,Bool.false_or] at mid
  cases cut : t i <;> simp_all [or_assoc]

theorem active_local_model {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {x : Nat → Bool} (on : f.eval x = true) :
    ∃ m : Slot → Bool, (localRows f).eval m = true ∧ m .left = true ∧ m .right = true := by
  let t (i : Nat) := !(read (f.getD i []) 0).eval x
  refine ⟨localAssignment true true x (fun _ => true) t, (localRows_eval f _).mpr ?_, rfl,rfl⟩
  intro i
  apply (gadget_eval _ _ _ _ _ _ _).mpr
  have row := (CNF.eval_eq_true_iff ..).mp on _ (List.getElem_mem i.isLt)
  rw [read_clause_eval (shape _ (List.getElem_mem i.isLt))] at row
  unfold t
  simp only [List.getD_eq_getElem _ _ i.isLt]
  change ((read f[i] 0).eval x || (read f[i] 1).eval x || (read f[i] 2).eval x) = true at row
  cases first : (read f[i] 0).eval x
  · exact ⟨rfl,rfl,by simpa only [first,Bool.not_not,Bool.false_or] using row⟩
  · exact ⟨rfl,rfl,rfl⟩

theorem evaluate_endpoint (a : Slot → Bool) :
    a = localAssignment (a .left) (a .right) (fun n => a (.orig n))
      (fun i => a (.head i)) (fun i => a (.tail i)) := by
  funext q
  cases q <;> rfl

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin
