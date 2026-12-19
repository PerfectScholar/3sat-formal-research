import CslibFrontier.Logics.Propositional.CNF
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! A grid of visible bits has a width-three NAE extension with only linearly many selectors. -/
namespace CanonicalResidual.NAEGrid

open Cslib.Logic.PL

abbrev Cell (d : Nat) := Fin d × Fin d
abbrev Label := Bool × Bool
abbrev Aux (d : Nat) := Label × (Fin d ⊕ Fin (d+1))
abbrev Name (d : Nat) := Cell d ⊕ Aux d

def marker {d : Nat} (l : Label) (i : Fin d) : Name d := .inr (l,.inl i)
def stage {d : Nat} (l : Label) (i : Fin (d+1)) : Name d := .inr (l,.inr i)

def link {d : Nat} (l : Label) (i : Fin d) : Clause (Name d) :=
  [(stage l i.castSucc,false),(marker l i,true),(stage l i.succ,true)]

def selectors (d : Nat) (l : Label) : CNF (Name d) :=
  [(stage l 0,true)] :: [(stage l (Fin.last d),false)] :: (List.finRange d).map (link l)

def guard {d : Nat} (b : Bool) (i j : Fin d) : Clause (Name d) :=
  [(marker (b,false) i,false),(marker (b,true) j,false),(.inl (i,j),b)]

def guards (d : Nat) (b : Bool) : CNF (Name d) :=
  (List.finRange d).flatMap fun i => (List.finRange d).map (guard b i)

def formula (d : Nat) : CNF (Name d) :=
  [false,true].flatMap fun b => selectors d (b,false) ++ (selectors d (b,true) ++ guards d b)

def Mixed {d : Nat} (a : Cell d → Bool) : Prop := ∀ b : Bool, ∃ c, a c = b

private theorem selected {d : Nat} {l : Label} {a : Name d → Bool} (yes : (selectors d l).eval a = true) :
    ∃ i : Fin d, a (marker l i) = true := by
  by_contra none
  have clauses := (CNF.eval_eq_true_iff ..).mp yes
  have start : a (stage l 0) = true := by
    have head := clauses [(stage l 0,true)] (by simp [selectors])
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using head
  have finish : a (stage l (Fin.last d)) = false := by
    have last := clauses [(stage l (Fin.last d),false)] (by simp [selectors])
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using last
  have follow (i : Fin d) (old : a (stage l i.castSucc) = true) : a (stage l i.succ) = true := by
    have no : a (marker l i) = false := Bool.eq_false_iff.mpr (fun h => none ⟨i,h⟩)
    have step := clauses (link l i) (by simp [selectors])
    simpa [link,Clause.eval_cons,Clause.eval_nil,Literal.eval,old,no] using step
  have all (n : Nat) (hn : n < d+1) : a (stage l ⟨n,hn⟩) = true := by
    induction n with
    | zero => exact start
    | succ n ih =>
      let i : Fin d := ⟨n,by omega⟩
      exact follow i (ih (by omega))
  have endTrue : a (stage l (Fin.last d)) = true := all d (by omega)
  rw [finish] at endTrue
  contradiction

private def index {d : Nat} (choose : Bool → Cell d) (l : Label) : Fin d :=
  if l.2 then (choose l.1).2 else (choose l.1).1

private def extend {d : Nat} (visible : Cell d → Bool) (choose : Bool → Cell d) : Name d → Bool
  | .inl c => visible c
  | .inr (l,.inl i) => i == index choose l
  | .inr (l,.inr i) => decide (i.val ≤ (index choose l).val)

private theorem selectors_extend {d : Nat} (visible : Cell d → Bool) (choose : Bool → Cell d) (l : Label) :
    (selectors d l).eval (extend visible choose) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  simp only [selectors,List.mem_cons,List.mem_map] at hr
  rcases hr with rfl | rfl | ⟨i,_,rfl⟩
  · apply (Clause.eval_eq_true_iff ..).mpr
    exact ⟨(stage l 0,true),by simp,by simp [stage,extend]⟩
  · apply (Clause.eval_eq_true_iff ..).mpr
    exact ⟨(stage l (Fin.last d),false),by simp,by simp [stage,extend,Fin.last]⟩
  · apply (Clause.eval_eq_true_iff ..).mpr
    rcases lt_trichotomy i.val (index choose l).val with less | same | more
    · have next : i.val+1 ≤ (index choose l).val := by omega
      exact ⟨(stage l i.succ,true),by simp [link],by simpa [stage,extend] using next⟩
    · have eq : i = index choose l := Fin.ext same
      exact ⟨(marker l i,true),by simp [link],by simp [marker,extend,eq]⟩
    · exact ⟨(stage l i.castSucc,false),by simp [link],by simpa [stage,extend] using more⟩

private theorem guards_extend {d : Nat} (visible : Cell d → Bool) (choose : Bool → Cell d)
    (correct : ∀ b, visible (choose b) = b) (b : Bool) : (guards d b).eval (extend visible choose) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,_,fromRow⟩ := List.mem_flatMap.mp hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp fromRow
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases row : i = (choose b).1
  · by_cases col : j = (choose b).2
    · exact ⟨(.inl (i,j),b),by simp [guard],by simpa [extend,row,col] using correct b⟩
    · exact ⟨(marker (b,true) j,false),by simp [guard],by simp [marker,extend,index,col]⟩
  · exact ⟨(marker (b,false) i,false),by simp [guard],by simp [marker,extend,index,row]⟩

theorem exact_projection {d : Nat} (visible : Cell d → Bool) :
    (∃ a : Name d → Bool, (∀ c, a (.inl c) = visible c) ∧ (formula d).eval a = true) ↔ Mixed visible := by
  constructor
  · rintro ⟨a,ext,model⟩ b
    have bitIn : b ∈ [false,true] := by cases b <;> simp
    have all := (CNF.eval_flatMap_eq_true_iff ..).mp model b bitIn
    rw [CNF.eval_append,CNF.eval_append,Bool.and_eq_true,Bool.and_eq_true] at all
    obtain ⟨i,im⟩ := selected all.1
    obtain ⟨j,jm⟩ := selected all.2.1
    have cellIn : guard b i j ∈ guards d b := List.mem_flatMap.mpr
      ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩
    have hit := (CNF.eval_eq_true_iff ..).mp all.2.2 _ cellIn
    exact ⟨(i,j),by simpa [guard,Clause.eval_cons,Clause.eval_nil,Literal.eval,im,jm,ext] using hit⟩
  · intro mixed
    choose witness value using mixed
    refine ⟨extend visible witness,fun _ => rfl,?_⟩
    apply (CNF.eval_flatMap_eq_true_iff ..).mpr
    intro b _
    rw [CNF.eval_append,CNF.eval_append,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨selectors_extend visible witness (b,false),selectors_extend visible witness (b,true),
      guards_extend visible witness value b⟩

theorem width (d : Nat) : ∀ r ∈ formula d, r.length ≤ 3 := by
  intro r hr
  obtain ⟨b,_,there⟩ := List.mem_flatMap.mp hr
  have selector_width (l : Label) (used : r ∈ selectors d l) : r.length ≤ 3 := by
    simp only [selectors,List.mem_cons,List.mem_map] at used
    rcases used with rfl | rfl | ⟨i,_,rfl⟩ <;> simp [link]
  rcases List.mem_append.mp there with first | last
  · exact selector_width _ first
  rcases List.mem_append.mp last with second | cell
  · exact selector_width _ second
  · obtain ⟨i,_,js⟩ := List.mem_flatMap.mp cell
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp js
    simp [guard]

theorem clause_count (d : Nat) : (formula d).length = 2*d^2 + 4*d + 8 := by
  have selectorSize (l : Label) : (selectors d l).length = d+2 := by simp [selectors]
  have gridSize (b : Bool) : (guards d b).length = d*d := by
    have rows (is : List (Fin d)) :
        (is.flatMap fun i => (List.finRange d).map (guard b i)).length = is.length*d := by
      induction is with
      | nil => simp
      | cons i rest ih => simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]
    simpa only [guards,List.length_finRange] using rows (List.finRange d)
  simp only [formula,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,selectorSize,gridSize]
  rw [pow_two]
  omega

theorem counts (d : Nat) : Fintype.card (Cell d) = d^2 ∧ Fintype.card (Aux d) = 8*d+4 := by
  constructor
  · simp [Fintype.card_prod,pow_two]
  · simp [Fintype.card_prod,Fintype.card_sum]
    omega

end CanonicalResidual.NAEGrid

#print axioms CanonicalResidual.NAEGrid.exact_projection
#print axioms CanonicalResidual.NAEGrid.width
#print axioms CanonicalResidual.NAEGrid.clause_count
#print axioms CanonicalResidual.NAEGrid.counts
