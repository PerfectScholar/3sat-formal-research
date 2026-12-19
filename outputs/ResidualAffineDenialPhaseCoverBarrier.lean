import ResidualAffineDenialPhaseCoverControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineDenialFusion (fuses fuses_exact)
open AffineClauseVolume (deny deny_exact)

def joint (c d : Row) (a : Assignment) : Bool := c.eval a && d.eval a

theorem mix_blocks_fusion {F : Equations} {c d t : Row} {x y z : Assignment}
    (hx : F.Holds x) (hy : F.Holds y) (hz : F.Holds z)
    (a : joint c d x = false) (b : joint c d y = false) (e : joint c d z = false)
    (g : joint c d (fun v => x v + y v + z v) = true) :
    fuses ((F,(c,d)),t) = false := by
  apply Bool.eq_false_iff.mpr
  intro can
  have exactAt := (fuses_exact _ _ _ _).mp can
  have tx := (deny_exact t x).mpr ((exactAt x hx).trans a)
  have ty := (deny_exact t y).mpr ((exactAt y hy).trans b)
  have tz := (deny_exact t z).mpr ((exactAt z hz).trans e)
  have stillFalse := (deny_exact t _).mp (AffineWidthTwo.mix3 tx ty tz)
  have yes := (exactAt _ (AffineWidthTwo.mix3 hx hy hz)).trans g
  exact Bool.false_ne_true (stillFalse.symm.trans yes)

def cubeModel (word : Fin 8) (v : Nat) : Bool :=
  if v = 0 then word.val.testBit 0 else if v = 1 then word.val.testBit 1 else if v = 2 then word.val.testBit 2
  else if v = 3 then word.val.testBit 1 + word.val.testBit 2
  else if v = 4 then word.val.testBit 0 + word.val.testBit 2 else false

theorem cube_board (word : Fin 8) : board.Holds (cubeModel word) := by
  intro e he
  simp only [board,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl <;> fin_cases word <;> decide +kernel

def indexed (i : Fin 4) : Row :=
  (core false)[i.val]'(by simp [core,AffineClauseVolume.BoundedOverlap.Controls.residual])

set_option maxHeartbeats 5000000
set_option maxRecDepth 6200

private def increasingWitness (i j : Fin 4) : Fin 8 × Fin 8 × Fin 8 :=
  if i = 0 then (0,1,if j = 1 then 2 else if j = 2 then 3 else 5)
  else if i = 1 then (2,4,if j = 2 then 3 else 5) else (3,6,5)

private def witness (i j : Fin 4) : Fin 8 × Fin 8 × Fin 8 :=
  if i < j then increasingWitness i j else increasingWitness j i

private theorem witness_checks (i j : Fin 4) : i ≠ j →
    let (x,y,z) := witness i j
    joint (indexed i) (indexed j) (cubeModel x) = false ∧
      joint (indexed i) (indexed j) (cubeModel y) = false ∧
      joint (indexed i) (indexed j) (cubeModel z) = false ∧
      joint (indexed i) (indexed j) (fun v => cubeModel x v + cubeModel y v + cubeModel z v) = true := by
  fin_cases i <;> fin_cases j <;> intro ne <;> first | exact (ne rfl).elim | decide +kernel

theorem core_pair_witness (i j : Fin 4) (ne : i ≠ j) :
    ∃ x y z : Fin 8, joint (indexed i) (indexed j) (cubeModel x) = false ∧
      joint (indexed i) (indexed j) (cubeModel y) = false ∧
      joint (indexed i) (indexed j) (cubeModel z) = false ∧
      joint (indexed i) (indexed j) (fun v => cubeModel x v + cubeModel y v + cubeModel z v) = true := by
  rcases h : witness i j with ⟨x,y,z⟩
  exact ⟨x,y,z,by simpa only [h] using witness_checks i j ne⟩

private theorem indexed_of_mem {c : Row} (hc : c ∈ core false) : ∃ i, indexed i = c := by
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hc
  let j : Fin 4 := ⟨i,by simpa [core,AffineClauseVolume.BoundedOverlap.Controls.residual] using hi⟩
  exact ⟨j,eq⟩

theorem core_pair_no_fusion {c d : Row} (hc : c ∈ core false) (hd : d ∈ core false)
    (different : c ≠ d) (t : Row) : fuses ((board,(c,d)),t) = false := by
  obtain ⟨i,rfl⟩ := indexed_of_mem hc
  obtain ⟨j,rfl⟩ := indexed_of_mem hd
  have apart : i ≠ j := fun eq => different (congrArg indexed eq)
  obtain ⟨x,y,z,a,b,e,g⟩ := core_pair_witness i j apart
  exact mix_blocks_fusion (cube_board x) (cube_board y) (cube_board z) a b e g

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Controls

#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Controls.core_pair_no_fusion
