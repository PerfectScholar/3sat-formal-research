import ModThreeResidueSelection
import ModThreeResidueReadoutsHard

/-! Realize a two-bit readout instance by dense affine inequalities.
Each pivot packet is copied three times with distinct private pivots,
so a live readout coordinate cannot qualify as a two-row pivot. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.DenseCode

open ResiduePairs (Entry Ban)
open Peel (reads owners patch Accepts)

set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

def Supported (q : ResidueReadouts.Input) : Prop :=
  (∀ cs ∈ q.1,cs = [1,1]) ∧
    ∀ e ∈ q.2,e.1.1 < q.1.length ∧ e.2.1 < q.1.length ∧ e.1.1 ≠ e.2.1

def jobs (q : ResidueReadouts.Input) : List Ban := q.2 ++ (q.2 ++ q.2)

def count (q : ResidueReadouts.Input) : Nat := (jobs q).length

def width (q : ResidueReadouts.Input) : Nat := count q + 2*q.1.length

def left (q : ResidueReadouts.Input) (v : Nat) : Nat := count q + 2*v

def right (q : ResidueReadouts.Input) (v : Nat) : Nat := left q v + 1

def word (q : ResidueReadouts.Input) (v : Nat) : List F :=
  (List.range (width q)).map (fun i => if left q v == i || right q v == i then 1 else 0)

def atom (q : ResidueReadouts.Input) (j : Nat) (p : Entry) : Row :=
  ⟨(word q p.1).set j 1,p.2-2⟩

def job (q : ResidueReadouts.Input) (j : Nat) : Ban := (jobs q).getD j ((0,0),(0,0))

def bundle (q : ResidueReadouts.Input) (j : Nat) : System := [atom q j (job q j).1,atom q j (job q j).2]

def dense (q : ResidueReadouts.Input) : System := (List.range (count q)).flatMap (bundle q)

def board (q : ResidueReadouts.Input) : Nat × System := (width q,dense q)

theorem jobs_mem {q : ResidueReadouts.Input} {e : Ban} : e ∈ jobs q ↔ e ∈ q.2 := by
  simp [jobs]

theorem bound_left {q : ResidueReadouts.Input} {v : Nat} (h : v < q.1.length) :
    left q v < width q := by
  unfold left width
  omega

theorem bound_right {q : ResidueReadouts.Input} {v : Nat} (h : v < q.1.length) :
    right q v < width q := by
  unfold right left width
  omega

theorem pivot_in_width {q : ResidueReadouts.Input} {j : Nat} (h : j < count q) : j < width q := by
  unfold width
  omega

theorem job_mem {q : ResidueReadouts.Input} {j : Nat} (h : j < count q) : job q j ∈ q.2 := by
  apply jobs_mem.mp
  unfold job
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem _

theorem word_width (q : ResidueReadouts.Input) (v : Nat) : (word q v).length = width q := by
  simp [word]

theorem word_outside (q : ResidueReadouts.Input) (v i : Nat) (h : width q ≤ i) :
    (word q v).getD i 0 = 0 := by
  have none : (word q v)[i]? = none := List.getElem?_eq_none (by simpa [word_width] using h)
  simp [List.getD_eq_getElem?_getD,none]

theorem word_coord (q : ResidueReadouts.Input) (v i : Nat) (h : i < width q) :
    (word q v).getD i 0 = if left q v == i || right q v == i then 1 else 0 :=
  List.getD_map_range _ _ h

theorem word_zero_iff (q : ResidueReadouts.Input) (v i : Nat) (h : i < width q) :
    (word q v).getD i 0 = 0 ↔ i ≠ left q v ∧ i ≠ right q v := by
  rw [word_coord _ _ _ h]
  by_cases l : left q v = i
  · simp [l]
  · by_cases r : right q v = i
    · simp [r]
    · simp [l,r,Ne.symm l,Ne.symm r]

theorem word_pivot_zero {q : ResidueReadouts.Input} {j v : Nat} (fit : j < count q) :
    (word q v).getD j 0 = 0 := by
  apply (word_zero_iff q v j (pivot_in_width fit)).mpr
  simp only [right,left]
  omega

theorem atom_width (q : ResidueReadouts.Input) (j : Nat) (p : Entry) :
    (atom q j p).coeffs.length = width q := by
  simp [atom,word_width]

theorem atom_at_pivot {q : ResidueReadouts.Input} {j : Nat} (fit : j < count q) (p : Entry) :
    (atom q j p).coeffs.getD j 0 = 1 := by
  have h : j < (word q p.1).length := by simpa [word_width] using pivot_in_width fit
  simp [atom,List.getD_eq_getElem?_getD,h]

theorem atom_elsewhere (q : ResidueReadouts.Input) (j i : Nat) (p : Entry) (off : i ≠ j) :
    (atom q j p).coeffs.getD i 0 = (word q p.1).getD i 0 := by
  simp only [atom,List.getD_eq_getElem?_getD,List.getElem?_set,Ne.symm off,ite_false]

theorem pivot_reads {q : ResidueReadouts.Input} {j : Nat} (fit : j < count q) (p : Entry) :
    reads (atom q j p) j = true := by
  rw [reads,atom_at_pivot fit p]
  decide +kernel

theorem other_pivot_unread {q : ResidueReadouts.Input} {j i : Nat} (fit : i < count q)
    (off : i ≠ j) (p : Entry) : reads (atom q j p) i = false := by
  rw [reads,atom_elsewhere q j i p off,word_pivot_zero fit]
  decide +kernel

theorem side_reads {q : ResidueReadouts.Input} {j : Nat} (fit : j < count q) (p : Entry)
    (scope : p.1 < q.1.length) :
    reads (atom q j p) (left q p.1) = true ∧ reads (atom q j p) (right q p.1) = true := by
  have nl : left q p.1 ≠ j := by unfold left; omega
  have nr : right q p.1 ≠ j := by simp only [right,left]; omega
  rw [reads,reads,atom_elsewhere q j _ p nl,atom_elsewhere q j _ p nr,
    word_coord q p.1 _ (bound_left scope),word_coord q p.1 _ (bound_right scope)]
  simp

theorem tail_eq {q : ResidueReadouts.Input} {j : Nat} (fit : j < count q) (p : Entry) :
    PlanePivot.tail j (atom q j p) = word q p.1 := by
  have zero := word_pivot_zero (v := p.1) fit
  have valid : j < (word q p.1).length := by simpa [word_width] using pivot_in_width fit
  have read := atom_at_pivot fit p
  have scale : ParallelPivot.scale j (atom q j p) = 1 := read
  have aligned : (word q p.1).set j 0 = word q p.1 := by
    have atIndex : (word q p.1)[j] = 0 := by
      rwa [List.getD_eq_getElem _ _ valid] at zero
    simpa only [atIndex] using (List.set_getElem_self (as := word q p.1) (i := j) valid)
  rw [PlanePivot.tail,ParallelPivot.scaled,scale]
  simpa only [one_mul,List.map_id_fun',id_eq,atom,List.set_set] using aligned

theorem pole_eq {q : ResidueReadouts.Input} {j : Nat} (fit : j < count q) (p : Entry) :
    ParallelPivot.pole j (atom q j p) = p.2 := by
  have scale : ParallelPivot.scale j (atom q j p) = 1 := atom_at_pivot fit p
  rw [ParallelPivot.pole,scale]
  simp [atom]

theorem word_disjoint {q : ResidueReadouts.Input} {v w : Nat} (ne : v ≠ w) :
    ResidueLayout.separate (word q v) (word q w) = true := by
  have test (u t : List F) (h : ∀ i,u.getD i 0 = 0 ∨ t.getD i 0 = 0) :
      ResidueLayout.separate u t = true := by
    induction u generalizing t with
    | nil => rfl
    | cons a u ih =>
      cases t with
      | nil => rfl
      | cons b t =>
        have front : a = 0 ∨ b = 0 := h 0
        have rest (i : Nat) : u.getD i 0 = 0 ∨ t.getD i 0 = 0 := h (i+1)
        have all := ih t rest
        simpa [ResidueLayout.separate] using
          (show (a == 0 || b == 0) = true ∧ ResidueLayout.separate u t = true from
            ⟨by simpa [Bool.or_eq_true] using front,all⟩)
  apply test
  intro i
  by_cases fit : i < width q
  · rw [word_zero_iff _ _ _ fit,word_zero_iff _ _ _ fit]
    simp only [right,left]
    omega
  · exact Or.inl (word_outside q v i (Nat.le_of_not_gt fit))

theorem word_nonempty {q : ResidueReadouts.Input} {v : Nat} (fit : v < q.1.length) :
    (word q v).any (· != 0) = true := by
  have inWord : 1 ∈ word q v := by
    apply List.mem_map.mpr
    exact ⟨left q v,List.mem_range.mpr (bound_left fit),by simp⟩
  exact List.any_eq_true.mpr ⟨1,inWord,by decide +kernel⟩

theorem dense_member {q : ResidueReadouts.Input} {r : Row} :
    r ∈ dense q ↔ ∃ j < count q,r = atom q j (job q j).1 ∨ r = atom q j (job q j).2 := by
  simp only [dense,bundle,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]

theorem dense_width (q : ResidueReadouts.Input) : Width (width q) (dense q) := by
  intro r used
  obtain ⟨j,_,rfl | rfl⟩ := dense_member.mp used <;> exact atom_width _ _ _

theorem jobs_three (q : ResidueReadouts.Input) (e : Ban) (used : e ∈ q.2) :
    ∃ i j k, i < count q ∧ j < count q ∧ k < count q ∧
      i < j ∧ j < k ∧ job q i = e ∧ job q j = e ∧ job q k = e := by
  let a := q.2.idxOf e
  have fit : a < q.2.length := List.idxOf_lt_length_iff.mpr used
  have found : q.2.getD a ((0,0),(0,0)) = e := List.getD_idxOf used _
  refine ⟨a,q.2.length+a,q.2.length+q.2.length+a,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [count,jobs]; omega
  · simp [count,jobs]; omega
  · simp [count,jobs]; omega
  · omega
  · omega
  · rw [job,jobs,List.getD_append _ _ _ _ fit,found]
  · rw [job,jobs,List.getD_append_right _ _ _ _ (by omega),
      show q.2.length+a-q.2.length = a by omega,List.getD_append _ _ _ _ fit,found]
  · rw [job,jobs,List.getD_append_right _ _ _ _ (by omega),
      show q.2.length+q.2.length+a-q.2.length = q.2.length+a by omega,
      List.getD_append_right _ _ _ _ (by omega),show q.2.length+a-q.2.length = a by omega,found]

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.DenseCode
