import ResidualConflictTransversal
import ResidualFourChoicePairLearning
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT

/-! Each clause chooses a literal occurrence. The table forbids contrary
    choices on the same variable and leaves absent occurrence slots disabled. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput

open Cslib.Logic.PL Cslib.Complexity
open ConflictTransversal (Vertex actual block block_iff encode_exact edge_iff)

abbrev LocalTable := List (List Bool)
abbrev Table := List (List LocalTable)

def literalCompatible (l m : Literal Nat) : Bool :=
  (l.1 != m.1) || (l.2 == m.2)

theorem literalCompatible_exact (l m : Literal Nat) :
    literalCompatible l m = true ↔ (l.1 = m.1 → l.2 = m.2) := by
  by_cases same : l.1 = m.1 <;> simp [literalCompatible,same]

def localTable (r s : Clause Nat) : LocalTable :=
  r.map fun l => s.map (literalCompatible l)

def compile (f : CNF Nat) : Table :=
  f.map fun r => f.map (localTable r)

@[simp] theorem compile_length (f : CNF Nat) : (compile f).length = f.length := by
  simp [compile]

-- Build the indexed view once before asking any solver question.
def read (t : Table) : Edges t.length :=
  let rows := (t.map fun row => (row.map fun slab => (slab.map List.toArray).toArray).toArray).toArray
  fun i j a b =>
    let row := (rows[i.val]?).getD Array.empty
    let slab := (row[j.val]?).getD Array.empty
    let bits := (slab[(choiceIndex a).val]?).getD Array.empty
    (bits[(choiceIndex b).val]?).getD false

def position {n : Nat} (i : Fin n) (a : Choice) : Vertex :=
  (i.val,(choiceIndex a).val)

theorem compile_cell (f : CNF Nat) (i j : Fin (compile f).length) (a b : Choice) :
    read (compile f) i j a b =
      match actual f (position i a), actual f (position j b) with
      | some l, some m => literalCompatible l m
      | _, _ => false := by
  have hi : i.val < f.length := by simpa using i.isLt
  have hj : j.val < f.length := by simpa using j.isLt
  let r := f[i.val]
  let s := f[j.val]
  have rowI : f[i.val]? = some r := List.getElem?_eq_getElem hi
  have rowJ : f[j.val]? = some s := List.getElem?_eq_getElem hj
  simp only [read,compile,localTable,List.getElem?_toArray,List.getElem?_map,rowI,rowJ,
    Option.map_some,Option.getD_some,actual,position,Option.bind_some]
  have emptyBits (k : Nat) : (Array.empty (α := Bool))[k]? = none := Array.getElem?_empty
  cases aHit : r[(choiceIndex a).val]? <;> cases bHit : s[(choiceIndex b).val]? <;>
    simp [bHit,emptyBits]

private theorem actual_lt {f : CNF Nat} {v : Vertex} {l : Literal Nat}
    (present : actual f v = some l) : v.1 < (compile f).length := by
  cases row : f[v.1]? with
  | none => simp [actual,row] at present
  | some r => simpa using (List.getElem?_eq_some_iff.mp row).1

theorem has_literal {f : CNF Nat} {i : Fin (compile f).length} {a : Choice}
    (yes : read (compile f) i i a a = true) :
    ∃ l, actual f (position i a) = some l := by
  cases h : actual f (position i a) with
  | none =>
      have off : read (compile f) i i a a = false := by simp [compile_cell,h]
      exact (Bool.false_ne_true (off.symm.trans yes)).elim
  | some l => exact ⟨l,rfl⟩

private theorem actual_in_block {f : CNF Nat} {r : Clause Nat} {i : Nat}
    {v : Vertex} {l : Literal Nat} (row : f[i]? = some r) (same : v.1 = i)
    (present : actual f v = some l) : v ∈ block (r,i) := by
  have loc : r[v.2]? = some l := by simpa [actual,same,row] using present
  exact block_iff.mpr ⟨same,(List.getElem?_eq_some_iff.mp loc).1⟩

private def selected {f : CNF Nat} (w : Fin (compile f).length → Choice) (v : Vertex) : Bool :=
  if hi : v.1 < (compile f).length then (choiceIndex (w ⟨v.1,hi⟩)).val == v.2
  else false

private theorem selected_exact {f : CNF Nat} (w : Fin (compile f).length → Choice)
    (v : Vertex) (hi : v.1 < (compile f).length) :
    selected w v = true ↔ (choiceIndex (w ⟨v.1,hi⟩)).val = v.2 := by
  simp only [selected,dite_eq_left hi,beq_iff_eq]

theorem model_gives_transversal {f : CNF Nat} {w : Fin (compile f).length → Choice}
    (model : original (read (compile f)) w) : ConflictTransversal.HasTransversal (ConflictTransversal.encode f) := by
  refine ⟨selected w,?_,?_⟩
  · intro B used
    obtain ⟨⟨r,i⟩,loc,rfl⟩ := List.mem_map.mp used
    have row : f[i]? = some r := List.mem_zipIdx_iff_getElem?.mp loc
    have hi : i < (compile f).length := by simpa using (List.getElem?_eq_some_iff.mp row).1
    let j : Fin (compile f).length := ⟨i,hi⟩
    obtain ⟨l,actualVal⟩ := has_literal (model j j)
    exact ⟨position j (w j),actual_in_block row rfl actualVal,(selected_exact w _ hi).mpr rfl⟩
  · rintro ⟨v,u⟩ used one
    apply Bool.eq_false_of_not_eq_true
    intro two
    obtain ⟨l,m,atV,atU,pos,neg,same⟩ := edge_iff.mp used
    let i : Fin (compile f).length := ⟨v.1,actual_lt atV⟩
    let j : Fin (compile f).length := ⟨u.1,actual_lt atU⟩
    have readsV : position i (w i) = v := Prod.ext rfl ((selected_exact w v i.isLt).mp one)
    have readsU : position j (w j) = u := Prod.ext rfl ((selected_exact w u j.isLt).mp two)
    have both := model i j
    simp only [compile_cell,readsV,readsU,atV,atU] at both
    simp [literalCompatible,same,pos,neg] at both

private theorem index_fromIndex' (i : Fin 4) : choiceIndex (fromIndex i) = i := by
  fin_cases i <;> decide

theorem transversal_gives_model {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (has : ConflictTransversal.HasTransversal (ConflictTransversal.encode f)) :
    ∃ w, original (read (compile f)) w := by
  classical
  obtain ⟨chosen,hits,independent⟩ := has
  have choice (i : Fin (compile f).length) :
      ∃ a, chosen (position i a) = true ∧ ∃ l, actual f (position i a) = some l := by
    have hi : i.val < f.length := by simpa using i.isLt
    let r := f[i.val]
    have row : f[i.val]? = some r := List.getElem?_eq_getElem hi
    have inF := List.getElem_mem hi
    have available : block (r,i.val) ∈ (ConflictTransversal.encode f).1 :=
      List.mem_map_of_mem (List.mem_zipIdx_iff_getElem?.mpr row)
    obtain ⟨v,used,sel⟩ := hits _ available
    obtain ⟨same,slot⟩ := block_iff.mp used
    change v.2 < r.length at slot
    let k : Fin 4 := ⟨v.2,by have cap := width r inF; omega⟩
    have reads : position i (fromIndex k) = v := Prod.ext same.symm (by simp [position,index_fromIndex',k])
    have loc : actual f v = some r[v.2] := by
      simp [actual,same,row,List.getElem?_eq_getElem slot]
    exact ⟨fromIndex k,by rw [reads]; exact ⟨sel,_,loc⟩⟩
  let w (i : Fin (compile f).length) := Classical.choose (choice i)
  refine ⟨w,fun i j => ?_⟩
  obtain ⟨si,l,hi⟩ := Classical.choose_spec (choice i)
  obtain ⟨sj,m,hj⟩ := Classical.choose_spec (choice j)
  change chosen (position i (w i)) = true at si
  change chosen (position j (w j)) = true at sj
  change actual f (position i (w i)) = some l at hi
  change actual f (position j (w j)) = some m at hj
  rw [compile_cell,hi,hj]
  apply (literalCompatible_exact ..).mpr
  intro same
  cases left : l.2 <;> cases right : m.2
  · rfl
  · have bad := edge_iff.mpr ⟨m,l,hj,hi,right,left,same.symm⟩
    exact (Bool.false_ne_true ((independent _ bad sj).symm.trans si)).elim
  · have bad := edge_iff.mpr ⟨l,m,hi,hj,left,right,same⟩
    exact (Bool.false_ne_true ((independent _ bad si).symm.trans sj)).elim
  · rfl

theorem compile_exact (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) :
    (∃ w, original (read (compile f)) w) ↔ f.Satisfiable :=
  (show (∃ w, original (read (compile f)) w) ↔ ConflictTransversal.HasTransversal (ConflictTransversal.encode f)
    from ⟨fun ⟨_,model⟩ => model_gives_transversal model,transversal_gives_model width⟩).trans
    (encode_exact f)

def nCells (t : Table) : Nat :=
  ((t.flatten).flatten.map List.length).sum

theorem compile_cell_count (f : CNF Nat) :
    nCells (compile f) = (f.map List.length).sum * (f.map List.length).sum := by
  have countLocal (r s : Clause Nat) :
      ((localTable r s).map List.length).sum = r.length * s.length := by
    unfold localTable
    induction r with
    | nil => simp
    | cons l r ih =>
        simp only [List.map_cons,List.sum_cons,List.length_map,List.length_cons,Nat.add_mul,Nat.one_mul]
        rw [ih,Nat.add_comm]
  have strip (r : Clause Nat) (g : CNF Nat) :
      (((g.map (localTable r)).flatten).map List.length).sum = r.length * (g.map List.length).sum := by
    induction g with
    | nil => simp
    | cons s g ih =>
        simp only [List.map_cons,List.flatten_cons,List.map_append,List.sum_append,List.sum_cons]
        rw [countLocal,ih,Nat.mul_add]
  have full (g : CNF Nat) :
      (((g.map fun r => f.map (localTable r)).flatten).flatten.map List.length).sum =
        (g.map List.length).sum * (f.map List.length).sum := by
    induction g with
    | nil => simp
    | cons r g ih =>
        simp only [List.map_cons,List.flatten_cons,List.flatten_append,List.map_append,List.sum_append,
          List.sum_cons]
        rw [strip,ih,Nat.add_mul]
  exact full f

def widthCheck (f : CNF Nat) : Bool := f.all fun c => c.length ≤ 3

theorem widthCheck_exact (f : CNF Nat) :
    widthCheck f = true ↔ ∀ c ∈ f, c.length ≤ 3 := by simp [widthCheck,List.all_eq_true]

def reduce (f : CNF Nat) : Table := if widthCheck f then compile f else compile [[]]

def Decision : Set Table := {t | ∃ w, original (read t) w}

theorem reduce_exact (f : CNF Nat) : f ∈ ThreeSAT ↔ reduce f ∈ Decision := by
  by_cases yes : widthCheck f = true
  · have width := (widthCheck_exact f).mp yes
    change (∀ c ∈ f, c.length ≤ 3) ∧ f.Satisfiable ↔ _
    rw [and_iff_right width]
    simpa [reduce,yes,Decision] using (compile_exact f width).symm
  · have bad : ¬ (∀ c ∈ f, c.length ≤ 3) := fun w => yes ((widthCheck_exact f).mpr w)
    have unsat : ¬ CNF.Satisfiable ([[]] : CNF Nat) := by
      rintro ⟨a,h⟩
      simp [CNF.eval_cons] at h
    have emptyWidth : ∀ c ∈ ([[]] : CNF Nat), c.length ≤ 3 := by simp
    change (∀ c ∈ f, c.length ≤ 3) ∧ f.Satisfiable ↔ ∃ w, original (read (reduce f)) w
    rw [reduce,ite_eq_right yes,compile_exact _ emptyWidth]
    simp [bad,unsat]

def solveTable (t : Table) : Option Bool :=
  Replacement.PairLearning.solveWithPairLearning (read t)

theorem solveTable_exact {t : Table} {b : Bool} (hit : solveTable t = some b) :
    b = true ↔ t ∈ Decision := Replacement.PairLearning.solveWithPairLearning_exact hit

def solveRaw (f : CNF Nat) : Option Bool := solveTable (reduce f)

theorem solveRaw_exact {f : CNF Nat} {b : Bool} (hit : solveRaw f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (solveTable_exact hit).trans (reduce_exact f).symm

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput
