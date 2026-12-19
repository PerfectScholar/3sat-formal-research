import ResidualAffinePairClosurePackets

namespace CanonicalResidual.PinSummary.ExteriorScope.AffinePairClosurePackets.Obstruction

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open AffineConditionedPackets (System Source)

set_option maxHeartbeats 5200000
set_option maxRecDepth 25000

def edge (i : Fin 3) : Clause Nat := [(i.val,false),((i.val+1)%3,true)]

def cycle : Source := ([],List.ofFn edge)

def equalityBoard : System := [⟨[0,1],false⟩,⟨[1,2],false⟩]

theorem cycle_is_affine (a : Assignment) : cycle.2.eval a = true ↔ equalityBoard.Holds a := by
  have unfoldRows : cycle.2 = [edge 0,edge 1,edge 2] := by decide +kernel
  rw [unfoldRows]
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [edge,equalityBoard,AffineSystem.Holds,AffineEquation.Holds,CNF.eval,Clause.eval,Literal.eval,
      h0,h1,h2,Bool.add_eq_xor,Bool.xor]

private def readMask (a : Assignment) (m : Fin 8) (v : Nat) : Bool :=
  if v < 3 then m.val.testBit v else a v

private def mask (a : Assignment) : Fin 8 :=
  ⟨(if a 0 then 1 else 0) + (if a 1 then 2 else 0) + (if a 2 then 4 else 0),by
    cases a 0 <;> cases a 1 <;> cases a 2 <;> decide⟩

private theorem mask_exact (a : Assignment) {v : Nat} (within : v < 3) :
    (mask a).val.testBit v = a v := by
  have slot : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  simp only [mask]
  rcases slot with rfl | rfl | rfl <;>
    cases a 0 <;> cases a 1 <;> cases a 2 <;> decide

private theorem edge_local (i : Fin 3) (a : Assignment) (m : Fin 8) :
    (edge i).eval (readMask a m) = (edge i).eval (readMask (fun _ => false) m) := by
  have left : i.val < 3 := i.isLt
  have right : (i.val+1)%3 < 3 := Nat.mod_lt _ (by decide)
  simp [edge,Clause.eval,Literal.eval,readMask,left,right]

private def works (i j : Fin 3) (m : Fin 8) : Bool :=
  (edge i).eval (readMask (fun _ => false) m) && (edge j).eval (readMask (fun _ => false) m)

private theorem covering_masks :
    ∀ (i j : Fin 3) (m : Fin 8),∃ x y z : Fin 8,
      (Nat.xor (Nat.xor x.val y.val) z.val = m.val) ∧
      (works i j x && works i j y && works i j z) = true := by decide +kernel

theorem every_pair_spans : PairSpans cycle := by
  intro r hr t ht a _
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
  obtain ⟨x,y,z,shape,valid⟩ := covering_masks i j (mask a)
  refine ⟨readMask a x,readMask a y,readMask a z,?_,?_⟩
  · have model {m : Fin 8} (ok : works i j m = true) :
        cycle.1.Holds (readMask a m) ∧ (edge i).eval (readMask a m) = true ∧
          (edge j).eval (readMask a m) = true := by
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨by simp [cycle,AffineSystem.Holds],(edge_local i a m).trans l,(edge_local j a m).trans r⟩
    obtain ⟨xy,wz⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨wx,wy⟩ := Bool.and_eq_true_iff.mp xy
    intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact model wx
    · exact model wy
    · exact model wz
  · funext v
    by_cases within : v < 3
    · have bit : ((x.val ^^^ y.val) ^^^ z.val).testBit v = (mask a).val.testBit v :=
        congrArg (fun n : Nat => n.testBit v) shape
      rw [Nat.testBit_xor,Nat.testBit_xor,mask_exact a within] at bit
      simpa only [readMask,within,ite_true,Bool.add_eq_xor] using bit
    · simp only [readMask,within,ite_false]
      cases a v <;> rfl

theorem cycle_refused : certify cycle = none :=
  certify_none_of_pair_spans every_pair_spans (a := fun v => v == 0)
    (by simp [cycle,AffineSystem.Holds]) (by decide +kernel)

end CanonicalResidual.PinSummary.ExteriorScope.AffinePairClosurePackets.Obstruction
