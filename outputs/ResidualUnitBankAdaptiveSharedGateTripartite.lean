import ResidualHornPairLinearBarrier

/-! A signed tripartite attachment with a free root and enough private
incident rows to form two disjoint boundary witnesses. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.Tripartite

open Cslib.Logic.PL
open DistinctSupports (support support_mem support_triple)

set_option maxHeartbeats 1800000

def sign (i j : Nat) : Bool := decide ((i + 2 * j) % 9 < 4)

def row (i j : Nat) : Clause Nat :=
  [(9+i,sign i j),(18+j,sign i j),((i+j)%9,sign i j)]

def table : CNF Nat := (List.range 9).flatMap fun i => (List.range 9).map (row i)

theorem table_count : table.length = 81 := by decide

theorem mem_table {r : Clause Nat} : r ∈ table ↔ ∃ i < 9, ∃ j < 9, row i j = r := by
  simp [table,List.mem_flatMap,List.mem_map]

theorem literal_range {r : Clause Nat} (hr : r ∈ table) {l : Literal Nat} (hl : l ∈ r) : l.1 < 27 := by
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_table.mp hr
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> omega

theorem homogeneous {r : Clause Nat} (hr : r ∈ table) : ∃ b : Bool, ∀ l ∈ r, l.2 = b := by
  obtain ⟨i,_,j,_,rfl⟩ := mem_table.mp hr
  refine ⟨sign i j,?_⟩
  intro l hl
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> rfl

private theorem row_support (i j : Nat) : support (row i j) = {9+i,18+j,(i+j)%9} :=
  support_triple ..

private theorem shared_name {i j m n x : Nat} (hi : i < 9) (hj : j < 9) (hm : m < 9) (hn : n < 9)
    (first : x ∈ support (row i j)) (second : x ∈ support (row m n)) :
    (x = 9+i ∧ i = m) ∨ (x = 18+j ∧ j = n) ∨ (x = (i+j)%9 ∧ (i+j)%9 = (m+n)%9) := by
  simp only [row_support,Finset.mem_insert,Finset.mem_singleton] at first second
  rcases first with a | a | a <;> rcases second with b | b | b <;> omega

theorem table_linear : HornPair.LinearThree table := by
  constructor
  · rintro r used
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_table.mp used
    refine ⟨rfl,?_⟩
    have first : 9+i ∉ ({18+j,(i+j)%9} : Finset Nat) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    have second : 18+j ∉ ({(i+j)%9} : Finset Nat) := by
      simp only [Finset.mem_singleton]
      omega
    rw [row_support,Finset.card_insert_of_notMem first,Finset.card_insert_of_notMem second,Finset.card_singleton]
  · intro p hp q hq different
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_table.mp hp
    obtain ⟨m,hm,n,hn,rfl⟩ := mem_table.mp hq
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xp,xq⟩ := Finset.mem_inter.mp hx
    obtain ⟨yp,yq⟩ := Finset.mem_inter.mp hy
    have noBoth : ¬ (i = m ∧ j = n) := by
      rintro ⟨rfl,rfl⟩
      exact different rfl
    rcases shared_name hi hj hm hn xp xq with a | a | a <;>
      rcases shared_name hi hj hm hn yp yq with b | b | b <;> omega

def privateValue (k : Nat) : Bool := decide (9 ≤ k ∧ k < 18)

theorem private_true_literal {r : Clause Nat} (hr : r ∈ table) :
    ∃ l ∈ r, 0 < l.1 ∧ privateValue l.1 = l.2 := by
  obtain ⟨i,hi,j,_,rfl⟩ := mem_table.mp hr
  cases color : sign i j
  · refine ⟨(18+j,sign i j),by simp [row],by omega,?_⟩
    simp only [privateValue,color]
    exact decide_eq_false (by omega)
  · refine ⟨(9+i,sign i j),by simp [row],by omega,?_⟩
    simp only [privateValue,color]
    exact decide_eq_true (by omega)

theorem root_extends (b : Bool) :
    table.eval (fun k => if k = 0 then b else privateValue k) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨l,hl,nz,yes⟩ := private_true_literal hr
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa [Nat.ne_of_gt nz] using yes⟩

def incident (f : CNF Nat) (v : Nat) (b : Bool) : Finset (Clause Nat) :=
  f.toFinset.filter fun r => (v,b) ∈ r

theorem mem_incident {f : CNF Nat} {v : Nat} {b : Bool} {r : Clause Nat} :
    r ∈ incident f v b ↔ r ∈ f ∧ (v,b) ∈ r := by
  simp [incident]

private theorem degrees_computed : (List.range 27).all (fun v =>
    decide ((incident table v true).card = 4) && decide ((incident table v false).card = 5)) = true := by
  decide +kernel

theorem signed_degree {v : Nat} (bound : v < 27) (b : Bool) :
    (incident table v b).card = if b then 4 else 5 := by
  obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp degrees_computed v (List.mem_range.mpr bound))
  cases b
  · exact of_decide_eq_true neg
  · exact of_decide_eq_true pos

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.Tripartite
