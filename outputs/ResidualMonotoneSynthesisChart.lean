import ResidualMonotoneSynthesis

/-! Relabel actual boundary names and auxiliary assignments by synthesis indices. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis

open Cslib.Logic.PL

structure Chart (aux : Finset Nat) (blocks : Bool → Finset Nat) (k : Nat) where
  boundary : (side : Bool) → Fin 6 ≃ ↥(blocks side)
  columns : Fin k ≃ ↥aux
  origin : Phase aux

def sideOf (i : Nat) : Bool := decide (6 ≤ i)
def pos (side : Bool) (i : Fin 6) : Nat := i.val + (if side then 6 else 0)

theorem pos_mem (side : Bool) (i : Fin 6) : pos side i ∈ positions side := by
  cases side
  · exact List.mem_range.mpr i.isLt
  · exact List.mem_map_of_mem (List.mem_range.mpr i.isLt)

theorem position_exists {side : Bool} {n : Nat} (used : n ∈ positions side) :
    ∃ i : Fin 6, pos side i = n := by
  cases side
  · exact ⟨⟨n,List.mem_range.mp used⟩,rfl⟩
  · obtain ⟨j,bound,rfl⟩ := List.mem_map.mp used
    exact ⟨⟨j,List.mem_range.mp bound⟩,rfl⟩

theorem pos_injective (side : Bool) : Function.Injective (pos side) := by
  intro i j equal
  apply Fin.ext
  simpa [pos] using equal

theorem positions_nodup (side : Bool) : (positions side).Nodup := by cases side <;> decide

theorem sideOf_pos (side : Bool) (i : Fin 6) : sideOf (pos side i) = side := by
  cases side
  · exact decide_eq_false (Nat.not_le.mpr i.isLt)
  · exact decide_eq_true (by change 6 ≤ i.val + 6; omega)

theorem sideOf_mem {i : Nat} {side : Bool} (used : i ∈ positions side) : sideOf i = side := by
  obtain ⟨j,rfl⟩ := position_exists used
  exact sideOf_pos side j

namespace Chart

variable {aux : Finset Nat} {blocks : Bool → Finset Nat} {k : Nat}

def name (C : Chart aux blocks k) (n : Nat) : Nat :=
  (C.boundary (sideOf n) ⟨n % 6,Nat.mod_lt n (by decide)⟩).val

theorem name_pos (C : Chart aux blocks k) (side : Bool) (i : Fin 6) :
    C.name (pos side i) = (C.boundary side i).val := by
  have key : (⟨(pos side i) % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = i := by
    apply Fin.ext
    change (pos side i) % 6 = i.val
    cases side <;> simp [pos,Nat.mod_eq_of_lt i.isLt]
  unfold name
  rw [sideOf_pos,key]

theorem name_mem (C : Chart aux blocks k) {side : Bool} {n : Nat} (used : n ∈ positions side) :
    C.name n ∈ blocks side := by
  obtain ⟨i,rfl⟩ := position_exists used
  rw [name_pos]
  exact (C.boundary side i).property

theorem name_onto (C : Chart aux blocks k) (side : Bool) {v : Nat} (used : v ∈ blocks side) :
    ∃ n ∈ positions side, C.name n = v := by
  let i := (C.boundary side).symm ⟨v,used⟩
  exact ⟨pos side i,pos_mem side i,by simp [i,name_pos]⟩

theorem name_inj (C : Chart aux blocks k) {side : Bool} {i j : Nat}
    (inI : i ∈ positions side) (inJ : j ∈ positions side) (same : C.name i = C.name j) : i = j := by
  obtain ⟨u,rfl⟩ := position_exists inI
  obtain ⟨v,rfl⟩ := position_exists inJ
  rw [name_pos,name_pos] at same
  have equal := (C.boundary side).injective (Subtype.ext same)
  rw [equal]

def phase (C : Chart aux blocks k) (q : Nat) : Phase aux :=
  fun u => q.testBit ((C.columns.symm u).val) ^^ C.origin u

theorem phase_zero (C : Chart aux blocks k) : C.phase 0 = C.origin := by
  funext u
  simp [phase]

theorem phase_onto (C : Chart aux blocks k) (w : Phase aux) : ∃ q ∈ phases k, C.phase q = w := by
  let bits := List.ofFn (fun i : Fin k => w (C.columns i) ^^ C.origin (C.columns i))
  let z := BitVec.ofBoolListLE bits
  have size : bits.length = k := by simp [bits]
  refine ⟨z.toNat,List.mem_range.mpr (by simpa only [size] using z.isLt),?_⟩
  funext v
  let i := C.columns.symm v
  have atBit : z.toNat.testBit i.val = (w (C.columns i) ^^ C.origin (C.columns i)) := by
    change z.getLsbD i.val = _
    rw [BitVec.getLsbD_ofBoolListLE]
    simp [bits,List.getD_eq_getElem?_getD,i.isLt]
  change (z.toNat.testBit i.val ^^ C.origin v) = w v
  rw [atBit]
  simp [i]

def decodeInner (C : Chart aux blocks k) (entry : Nat × Bool) : Literal Nat :=
  if bound : entry.1 < k then
    let u := C.columns ⟨entry.1,bound⟩
    (u.val, entry.2 ^^ C.origin u)
  else (0,entry.2)

def decode (C : Chart aux blocks k) (r : Row) : Clause Nat :=
  r.exterior.map (fun i => (C.name i,true)) ++ r.interior.map C.decodeInner

theorem inner_decode (C : Chart aux blocks k) (i : Fin k) (b : Bool) :
    C.decodeInner (i.val,b) = ((C.columns i).val,b ^^ C.origin (C.columns i)) := by
  simp [decodeInner,i.isLt]

theorem inner_off (C : Chart aux blocks k) (q : Nat) (i : Fin k) (b : Bool) :
    C.phase q (C.columns i) ≠ (C.decodeInner (i.val,b)).2 ↔ q.testBit i.val ≠ b := by
  rw [inner_decode]
  simp only [phase,Equiv.symm_apply_apply,not_congr Bool.xor_left_inj]

end Chart

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis
