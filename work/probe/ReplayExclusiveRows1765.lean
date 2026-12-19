import ModThreeMixedExclusiveRows

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.ExclusiveRows.Replay

open Cslib.Logic.PL
open PairMasks (available seed)
open CoordinateMasks (coordinates)
open Signatures (trace)

set_option maxHeartbeats 5600000
set_option maxRecDepth 24000

private def pairAB := (⟨[0,0,0,0,0,1,1,0],0⟩ : Row)
private def pairAC := (⟨[0,0,0,0,0,1,0,1],0⟩ : Row)
private def pairBC := (⟨[0,0,0,0,0,0,1,1],0⟩ : Row)

private def need := (⟨[0,0,0,0,0,2,2,2],1⟩ : Row)
private def ban (allowC : Bool) : Row :=
  ⟨[0,0,0,0,0,2,2,if allowC then 1 else 2],0⟩

private def identity (v : Nat) : Row := ⟨(List.range 8).map fun j => if j == v then 1 else 0,0⟩

def base (omitAB allowC : Bool) : System :=
  [if omitAB then MixedMasks.zero 8 else pairAB,pairAC,pairBC,need,ban allowC] ++ [5,6,7].map identity

def input (omitAB allowC : Bool) : Input := ⟨8,
  [⟨[1,0,0,0,0,if omitAB then 0 else 2,if omitAB then 0 else 2,0],0⟩,
   ⟨[0,1,0,0,0,2,0,2],0⟩,
   ⟨[0,0,1,0,0,0,2,2],0⟩,
   ⟨[0,0,0,1,0,1,1,1],2⟩,
   ⟨[0,0,0,0,1,1,1,if allowC then 2 else 1],0⟩]⟩

theorem input_prepares (omitAB allowC : Bool) :
    coordinates 8 (trace 8 (input omitAB allowC).rows) = base omitAB allowC := by
  cases omitAB <;> cases allowC <;> decide +kernel

theorem previous_gate : ExclusiveChoice.firstPass 8 (base false true) [] = none := by
  have notThin : (base false true).all available = false := by decide +kernel
  unfold ExclusiveChoice.firstPass ExclusiveChoice.finish
  simp only [notThin,Bool.false_eq_true,ite_false]

theorem normalized_forms :
    residual (base false true) = [need,ban true] ∧
    compiled (residual (base false true)) = [[(5,true),(6,true),(7,true)],[(5,false)],[(6,false)]] := by
  decide +kernel

theorem accepts_wide : run (base false true) = some true := by decide +kernel

theorem rejects_wide : run (base false false) = some false := by decide +kernel

theorem drops_certificate : run (base true false) = none := by decide +kernel

private def both (v : Nat) := v == 5 || v == 6

theorem released_has_model :
    ∃ a : Nat → Bool,∀ r ∈ base true false,value r (seed 8 a) ≠ 2 := by
  refine ⟨both,?_⟩
  decide +kernel

theorem unconditional_compilation_wrong :
    ¬ ∃ a : Nat → Bool,(compiled (residual (base true false))).eval a = true := by
  have shape : compiled (residual (base true false)) =
      [[(5,true),(6,true),(7,true)],[(5,false)],[(6,false)],[(7,false)]] := by decide +kernel
  rw [shape]
  rintro ⟨a,h⟩
  cases x : a 5 <;> cases y : a 6 <;> cases z : a 7 <;>
    simp [CNF.eval_cons,Clause.eval_cons,Literal.eval,x,y,z] at h

private theorem solve_of_prepared {q : Problem}
    (checked : (ModThreeDense.checks q.1 && checkSide q.1.width q.2) = true)
    (feasible : ModThreeDense.decide q.1 = true) {b : Bool}
    (hit : run (MixedMasks.forms q.1.width (trace q.1.width q.1.rows) q.2) = some b) :
    solve q = some b := by
  have width : Width q.1.width q.1.rows := by
    simpa only [ModThreeDense.checks,Width,List.all_eq_true,beq_iff_eq] using (Bool.and_eq_true_iff.mp checked).1
  simp only [solve,solveWith,checked,ite_true,Signatures.prepare_exact q.1 width,feasible,Option.elim_some,verdict,hit,
    Option.orElse_some]

theorem source_returns_sat : solve (input false true,[]) = some true := by
  apply solve_of_prepared (q := (input false true,[])) (by decide +kernel) (by decide +kernel)
  change run (coordinates 8 (trace 8 (input false true).rows) ++ []) = some true
  rw [input_prepares,List.append_nil]
  exact accepts_wide

theorem source_returns_unsat : solve (input false false,[]) = some false := by
  apply solve_of_prepared (q := (input false false,[])) (by decide +kernel) (by decide +kernel)
  change run (coordinates 8 (trace 8 (input false false).rows) ++ []) = some false
  rw [input_prepares,List.append_nil]
  exact rejects_wide

def overlapFrame : CNF Nat :=
  [[(0,false),(1,false)],[(0,false),(2,false)],[(1,false),(2,false)],
   [(2,false),(3,false)],[(2,false),(4,false)],[(3,false),(4,false)],
   [(0,true)],[(3,true)]]

def wideOn (rhs : F) : System :=
  [⟨[1,2,2,0,0],rhs⟩,⟨[0,0,2,1,2],rhs⟩]

private def across (i : Nat) := i == 0 || i == 3

theorem separate_supports_decide :
    finish overlapFrame (wideOn 0) = some true ∧
    ExclusiveChoice.check (PinSummary.ExteriorScope.GuardImplicationTable.build overlapFrame) [0,1,2,3,4] = false := by
  decide +kernel

theorem remaining_long_demands_can_escape :
    finish overlapFrame (wideOn 1) = none ∧
    CNF.eval across overlapFrame = true ∧ ∀ r ∈ wideOn 1,value r (seed 5 across) ≠ 2 := by
  decide +kernel

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.ExclusiveRows.Replay
