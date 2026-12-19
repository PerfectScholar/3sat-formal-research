import ModThreeResidueBoundaryAliasFixed

/-! A surviving name is drawn from the original input. Cell count is
constant, giving a quadratic storage bound in the original bit length. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias.Fixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1400000
set_option maxRecDepth 20500

abbrev encCells := encList encCell
abbrev encState := encPair encCells encBool

def capacity (cs : List Cell) : Nat :=
  let n := (encCells cs).length
  2*(n*(12*n+11))+2

private theorem elem_bits (p : F) : (encElem p).length = 2 := rfl

theorem label_bits {cs : List Cell} {i : Nat} (used : i ∈ labels cs) :
    (encNat i).length ≤ (encCells cs).length := by
  change (encNat i).length ≤ (encList encCell cs).length
  obtain ⟨c,hc,here⟩ := List.mem_flatMap.mp used
  have bank := length_le_encList_of_mem encCell hc
  simp only [encCell_apply,encCellFields,length_encPair,elem_bits] at bank
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with rfl | rfl | rfl <;> omega

private theorem cell_bits {n : Nat} {c : Cell} (x : (encNat c.x).length ≤ n)
    (y : (encNat c.y).length ≤ n) (z : (encNat c.z).length ≤ n) :
    (encCell c).length ≤ 6*n+5 := by
  simp only [encCell_apply,encCellFields,length_encPair,elem_bits]
  omega

private theorem bool_bits (b : Bool) : (encBool b).length = 1 := by cases b <;> rfl

theorem state_bits {cs : List Cell} {st : State} (same : st.1.length = cs.length)
    (source : labels st.1 ⊆ labels cs) : (encState st).length ≤ capacity cs := by
  let n := (encCells cs).length
  have each (c : Cell) (used : c ∈ st.1) :
      (encCell c).length ≤ 6*n+5 := by
    have bitBound (i : Nat) (port : i ∈ ports c) : (encNat i).length ≤ n :=
      label_bits (source (List.mem_flatMap.mpr ⟨c,used,port⟩))
    exact cell_bits (bitBound c.x (by simp [ports])) (bitBound c.y (by simp [ports]))
      (bitBound c.z (by simp [ports]))
  have whole : (encCells st.1).length ≤ st.1.length*(12*n+11) := by
    have h := length_encList_le encCell st.1 each
    convert h using 1; ring
  have count : st.1.length ≤ n := same ▸ length_le_length_encList encCell cs
  have total := whole.trans (Nat.mul_le_mul_right _ count)
  change (encPair encCells encBool st).length ≤ 2*(n*(12*n+11))+2
  simp only [length_encPair,bool_bits]
  omega

theorem capacity_polyBounded : PolyBounded (fun cs : List Cell => (encCells cs).length) capacity := by
  let size : PolyBounded (fun cs : List Cell => (encCells cs).length) (fun cs => (encCells cs).length) :=
    .self
  exact ((PolyBounded.const 2).mul (size.mul (((PolyBounded.const 12).mul size).add (.const 11)))).add (.const 2)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias.Fixed
