import ResidualHornSharedAffineNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedAffine

open Cslib.Logic.PL
open SharedClosure (Blocks boardModel shared)

set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

private def unit (v : Nat) (bit : Bool) : Mixed := ([],[[(v,bit)]])
private def zeroPins : Blocks := [unit 0 false,unit 1 false,unit 2 false]
private def parity (rhs : Bool) : Mixed := ([⟨[0,1,2],rhs⟩],[])
private def parityBoard (rhs : Bool) : Blocks := parity rhs :: zeroPins

theorem ternary_parity_repaired :
    SharedBinary.run 1 (parityBoard true) = none ∧
    run 1 (parityBoard true) = some false ∧ solve 1 (parityBoard false) = some true := by
  decide +kernel

private def complementary : AffineRows.Equations := [⟨[1,3],true⟩,⟨[2,4],true⟩]
private def guard : Mixed := (complementary,[[(3,false),(4,false),(0,true)]])
private def free : Mixed := (complementary,[[(0,false),(0,true)]])
private def guardedBoard : Blocks := guard :: zeroPins
private def freeBoard : Blocks := free :: zeroPins

theorem guard_hull_control :
    hull 2 (guard,shared guardedBoard) = [] ∧ hull 2 (free,shared freeBoard) = [] := by
  decide +kernel

private theorem pinned (a : Nat → Bool) (v : Nat) (h : MixedHolds (unit v false) a) : a v = false := by
  have t := h.2
  simpa [unit,CNF.eval_cons,Clause.eval_cons,Literal.eval] using t

theorem identical_affine_and_binary_limit :
    SharedBinary.frame 2 (guardedBoard,shared guardedBoard) = SharedBinary.frame 2 (freeBoard,shared freeBoard) ∧
    frame 2 (guardedBoard,shared guardedBoard) = frame 2 (freeBoard,shared freeBoard) ∧
    run 2 freeBoard = some true ∧ run 2 guardedBoard = none ∧ ¬ ∃ a, boardModel guardedBoard a := by
  have scope : shared guardedBoard = shared freeBoard := by decide +kernel
  refine ⟨by decide +kernel,?_,by decide +kernel,by decide +kernel,?_⟩
  · change hull 2 (guard,shared guardedBoard) ++ (zeroPins.flatMap fun b => hull 2 (b,shared guardedBoard)) =
      hull 2 (free,shared freeBoard) ++ (zeroPins.flatMap fun b => hull 2 (b,shared freeBoard))
    rw [guard_hull_control.1,guard_hull_control.2,scope]
  · rintro ⟨a,model⟩
    have p0 := pinned a 0 (model (unit 0 false) (by simp [guardedBoard,zeroPins]))
    have p1 := pinned a 1 (model (unit 1 false) (by simp [guardedBoard,zeroPins]))
    have p2 := pinned a 2 (model (unit 2 false) (by simp [guardedBoard,zeroPins]))
    obtain ⟨affine,ordinary⟩ := model guard (by simp [guardedBoard])
    have q3 := affine ⟨[1,3],true⟩ (by simp [guard,complementary])
    have q4 := affine ⟨[2,4],true⟩ (by simp [guard,complementary])
    have p3 : a 3 = true := by simpa [AffineEquation.Holds,Bool.add_eq_xor,p1] using q3
    have p4 : a 4 = true := by simpa [AffineEquation.Holds,Bool.add_eq_xor,p2] using q4
    simp [guard,CNF.eval_cons,Clause.eval_cons,Literal.eval,p0,p3,p4] at ordinary

theorem inconsistent_local_control :
    hull 1 (([⟨[],true⟩],[]),[0,1]) = impossible ∧ solve 1 [([⟨[],true⟩],[])] = some false := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedAffine
