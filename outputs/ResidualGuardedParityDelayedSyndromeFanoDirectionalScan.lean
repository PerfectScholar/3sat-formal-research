import ResidualAffineCoordinateSpan
import ResidualGuardedParityDelayedSyndromeConditionalFanoScan

/-! A finite directional certificate for three Fano clauses in each one-bit slice. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoConditional

open Cslib.Logic.PL
open AffineCoordinateSpan (setBit)

private def mask (accepts : Word → Bool) : BitVec 256 :=
  (BitVec.ofBoolListLE (List.ofFn accepts)).cast (by simp only [List.length_ofFn])

private theorem mask_bit (accepts : Word → Bool) (w : Word) :
    (mask accepts).getLsbD w.val = accepts w := by
  have inside : w.val < (List.ofFn accepts).length := by
    rw [List.length_ofFn]
    exact w.isLt
  rw [mask, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside]
  exact List.getElem_ofFn inside

private def bothValues (u : Fin 8) (i : Fin 15) (w : Word) : Bool :=
  (row i).eval (setBit (bits w) u false) && (row i).eval (setBit (bits w) u true)

-- The following tables are checked against the clause and bit definitions by the kernel.
private def directionMasks : Array (Array (BitVec 256)) := #[
  #[0xfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc#256, 0x3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff#256, 0xffffffffffffccccffffffffffffccccffffffffffffccccffffffffffffcccc#256, 0x3333ffffffffffff3333ffffffffffff3333ffffffffffff3333ffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffffffffffffffcccccccccccccccc#256, 0x3333333333333333ffffffffffffffffffffffffffffffffffffffffffffffff#256, 0xfffffffffffffffffffff0f0fffff0f0fffffffffffffffffffff0f0fffff0f0#256, 0xf0fffff0f0fffffffffffffffffffff0f0fffff0f0fffffffffffffffffffff#256, 0xfffffffffffffffffffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0#256, 0xf0f0f0fffffffff0f0f0f0fffffffffffffffffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffff00ffffff00ffffff00ffffff00#256, 0xffffff00ffffff00ffffff00ffffffffffffffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffff00ff00ffffffffffffffffffffffffff00ff00#256, 0xff00ffffffffffffffffffffffffff00ff00ffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff#256],
  #[0xfff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0#256, 0xfff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff#256, 0xffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000#256, 0xffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000#256, 0xffffffffffffffffffffffffffffffffffffffffffffffff#256, 0xfffffffffffffffffffff0f0fffff0f0fffffffffffffffffffff0f0fffff0f0#256, 0xf0fffff0f0fffffffffffffffffffff0f0fffff0f0fffffffffffffffffffff#256, 0xfffffffffffffffffffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0#256, 0xf0f0f0fffffffff0f0f0f0fffffffffffffffffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffff00ffffff00ffffff00ffffff00#256, 0xffffff00ffffff00ffffff00ffffffffffffffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffff00ff00ffffffffffffffffffffffffff00ff00#256, 0xff00ffffffffffffffffffffffffff00ff00ffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff#256],
  #[0xffccffccffccffccffccffccffccffccffccffccffccffccffccffccffccffcc#256, 0x33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff#256, 0xffffffffffffccccffffffffffffccccffffffffffffccccffffffffffffcccc#256, 0x3333ffffffffffff3333ffffffffffff3333ffffffffffff3333ffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffffffffffffffcccccccccccccccc#256, 0x3333333333333333ffffffffffffffffffffffffffffffffffffffffffffffff#256, 0xffffffffffffffffffff0000ffff0000ffffffffffffffffffff0000ffff0000#256, 0xffff0000ffffffffffffffffffff0000ffff0000ffffffffffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffffff00000000ffffffff00000000#256, 0xffffffff00000000ffffffffffffffffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffff00ffffff00ffffff00ffffff00#256, 0xffffff00ffffff00ffffff00ffffffffffffffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffff00ff00ffffffffffffffffffffffffff00ff00#256, 0xff00ffffffffffffffffffffffffff00ff00ffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff#256],
  #[0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc#256, 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f#256, 0xffffffffffffccccffffffffffffccccffffffffffffccccffffffffffffcccc#256, 0x3333ffffffffffff3333ffffffffffff3333ffffffffffff3333ffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffffffffffffffcccccccccccccccc#256, 0x3333333333333333ffffffffffffffffffffffffffffffffffffffffffffffff#256, 0xfffffffffffffffffffff0f0fffff0f0fffffffffffffffffffff0f0fffff0f0#256, 0xf0fffff0f0fffffffffffffffffffff0f0fffff0f0fffffffffffffffffffff#256, 0xfffffffffffffffffffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0#256, 0xf0f0f0fffffffff0f0f0f0fffffffffffffffffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffffffffffffff0000ffff0000ffff0000ffff0000#256, 0xffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffff00000000ffffffffffffffffffffffff00000000#256, 0xffffffffffffffffffffffff00000000ffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff#256],
  #[0xfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc#256, 0x3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff#256, 0xffffffffccccccccffffffffccccccccffffffffccccccccffffffffcccccccc#256, 0x33333333ffffffff33333333ffffffff33333333ffffffff33333333ffffffff#256, 0xffffffffffffffffffffffffffffffffffffffffffffffffcccccccccccccccc#256, 0x3333333333333333ffffffffffffffffffffffffffffffffffffffffffffffff#256, 0xfffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0#256, 0xf0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff#256, 0xfffffffffffffffffffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0#256, 0xf0f0f0fffffffff0f0f0f0fffffffffffffffffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00#256, 0xff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffff00ff00ffffffffffffffffffffffffff00ff00#256, 0xff00ffffffffffffffffffffffffff00ff00ffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff#256],
  #[0xfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc#256, 0x3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff#256, 0xffffccccffffccccffffccccffffccccffffccccffffccccffffccccffffcccc#256, 0x3333ffff3333ffff3333ffff3333ffff3333ffff3333ffff3333ffff3333ffff#256, 0xffffffffffffffffffffffffffffffffffffffffffffffffcccccccccccccccc#256, 0x3333333333333333ffffffffffffffffffffffffffffffffffffffffffffffff#256, 0xfffffffffffffffffffff0f0fffff0f0fffffffffffffffffffff0f0fffff0f0#256, 0xf0fffff0f0fffffffffffffffffffff0f0fffff0f0fffffffffffffffffffff#256, 0xfffffffffffffffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0#256, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffff00ffffff00ffffff00ffffff00#256, 0xffffff00ffffff00ffffff00ffffffffffffffffffffffffffffffffffffff#256, 0xffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00#256, 0xff00ff00ff00ffffffffffffffffff00ff00ff00ff00ffffffffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff#256],
  #[0xfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc#256, 0x3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff#256, 0xffffffffffffccccffffffffffffccccffffffffffffccccffffffffffffcccc#256, 0x3333ffffffffffff3333ffffffffffff3333ffffffffffff3333ffffffffffff#256, 0xffffffffffffffffffffffffffffffffcccccccccccccccccccccccccccccccc#256, 0x33333333333333333333333333333333ffffffffffffffffffffffffffffffff#256, 0xfffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0#256, 0xf0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff#256, 0xfffffffffffffffffffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0#256, 0xf0f0f0fffffffff0f0f0f0fffffffffffffffffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffff00ffffff00ffffff00ffffff00#256, 0xffffff00ffffff00ffffff00ffffffffffffffffffffffffffffffffffffff#256, 0xffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00#256, 0xff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff#256, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff#256],
  #[0xfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc#256, 0x3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff#256, 0xffffffffffffccccffffffffffffccccffffffffffffccccffffffffffffcccc#256, 0x3333ffffffffffff3333ffffffffffff3333ffffffffffff3333ffffffffffff#256, 0xffffffffffffffffccccccccccccccccffffffffffffffffcccccccccccccccc#256, 0x3333333333333333ffffffffffffffff3333333333333333ffffffffffffffff#256, 0xfffffffffffffffffffff0f0fffff0f0fffffffffffffffffffff0f0fffff0f0#256, 0xf0fffff0f0fffffffffffffffffffff0f0fffff0f0fffffffffffffffffffff#256, 0xfffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0#256, 0xf0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff#256, 0xffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00#256, 0xffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff#256, 0xffffffffffffffffffffffffff00ff00ffffffffffffffffffffffffff00ff00#256, 0xff00ffffffffffffffffffffffffff00ff00ffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff#256]
]

private def pinMasks : Array (Array (BitVec 256)) := #[
  #[0x5555555555555555555555555555555555555555555555555555555555555555#256, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa#256],
  #[0x3333333333333333333333333333333333333333333333333333333333333333#256, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc#256],
  #[0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0#256],
  #[0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff#256, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00#256],
  #[0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff#256, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000#256],
  #[0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff#256, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000#256],
  #[0xffffffffffffffff0000000000000000ffffffffffffffff#256, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000#256],
  #[0xffffffffffffffffffffffffffffffff#256, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000#256]
]

private def directionMask (u : Fin 8) (i : Fin 15) : BitVec 256 := (directionMasks[u.val]!)[i.val]!

private def pinMask (v : Fin 8) (b : Bool) : BitVec 256 := (pinMasks[v.val]!)[b.toNat]!

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem directionMask_exact : ∀ (u : Fin 8) (i : Fin 15),
    directionMask u i = mask (bothValues u i) := by
  decide +kernel

set_option maxRecDepth 50000 in
private theorem pinMask_exact : ∀ (v : Fin 8) (b : Bool),
    pinMask v b = mask (fun w => bits w v == b) := by
  decide +kernel

private def joint (p u : Fin 8) (b : Bool) (i j k : Fin 15) : BitVec 256 :=
  pinMask p b &&& directionMask u i &&& directionMask u j &&& directionMask u k

set_option maxRecDepth 50000 in
set_option maxHeartbeats 12000000 in
private theorem joint_nonzero (p : Fin 8) :
    ∀ (u : Fin 8) (b : Bool) (i j k : Fin 15), p ≠ u → joint p u b i j k ≠ 0 := by
  fin_cases p <;> decide +kernel

private theorem witness {m : BitVec 256} (nonzero : m ≠ 0) :
    ∃ w : Word, m.getLsbD w.val = true := by
  by_contra missing
  apply nonzero
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  change m.getLsbD i = (0#256).getLsbD i
  rw [BitVec.getLsbD_zero]
  cases bit : m.getLsbD i
  · rfl
  · exact False.elim (missing ⟨⟨i,hi⟩,bit⟩)

theorem direction_for_three (p u : Fin 8) (different : p ≠ u) (b : Bool) (i j k : Fin 15) :
    ∃ w : Word, bits w p = b ∧ ∀ c : Bool,
      (row i).eval (setBit (bits w) u c) = true ∧
      (row j).eval (setBit (bits w) u c) = true ∧
      (row k).eval (setBit (bits w) u c) = true := by
  obtain ⟨w,hit⟩ := witness (joint_nonzero p u b i j k different)
  simp only [joint,BitVec.getLsbD_and,pinMask_exact,directionMask_exact,mask_bit,bothValues,
    Bool.and_eq_true,beq_iff_eq] at hit
  use w,hit.1.1.1
  intro c
  cases c
  · exact ⟨hit.1.1.2.1,hit.1.2.1,hit.2.1⟩
  · exact ⟨hit.1.1.2.2,hit.1.2.2,hit.2.2⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoConditional

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.FanoConditional.direction_for_three

