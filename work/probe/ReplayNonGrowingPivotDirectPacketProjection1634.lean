import ResidualNonGrowingPivotDirectPacketProjection
import ReplayNonGrowingPivotPacketBarrier1633

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Direct.Replay

open Cslib.Logic.PL
open TwoShared (arm)
open ParityElimination (ParityCNF parityEval)
open PacketBarrier

def left : Edge := (((0,true),(1,true)),((2,true),(3,true)))
def right : Edge := (((0,true),(1,false)),((2,false),(3,false)))
def independent : Edge := (((4,false),(1,true)),((2,true),(3,true)))
def mixed : Bank := [left,right,independent]
def visibleModel (v : Nat) : Bool := v == 1

theorem mixed_guards : mixed.map (privatePivot mixed) = [false,false,true] := by decide +kernel

theorem mixed_size : (compile mixed).length = 7 := by decide +kernel

def blanketProjection (b : Bank) : ParityCNF := b.flatMap projected

theorem blanketProjection_wrong : parityEval (blanketProjection mixed) visibleModel = true := by
  decide +kernel

theorem shared_conflict : ¬ (encode mixed).Satisfiable := by
  rintro ⟨a,model⟩
  have h := (encode_exact mixed a).mp model
  have l := h left (by simp [mixed])
  have r := h right (by simp [mixed])
  rw [arm,packet_count] at l r
  cases t : a 0 <;> cases x : a 1 <;> cases y : a 2 <;> cases z : a 3 <;>
    simp [left,right,Literal.eval,t,x,y,z,weight] at l r

theorem guarded_keeps_conflict : ¬ ∃ a, parityEval (compile mixed) a = true :=
  fun h => shared_conflict ((compile_sat mixed).mp h)

theorem restores_negative_literal :
    restore mixed visibleModel 4 = false ∧ (independent.1.1.eval (restore mixed visibleModel)) = true := by
  decide +kernel

theorem refuses_uncovered :
    prepare [[(0,true),(1,true),(2,true)]] = none := by decide +kernel

theorem fano_answers :
    (¬ ∃ a, parityEval (compileRaw (raw PacketBarrier.Replay.source)) a = true) ∧
    (∃ a, parityEval (compileRaw (raw PacketBarrier.Replay.flipped)) a = true) := by
  obtain ⟨unsat,sat⟩ := PacketBarrier.Replay.compiled_pair_answers
  obtain ⟨coverSource,coverFlip⟩ := PacketBarrier.Replay.recognized_pair
  exact ⟨fun h => unsat ((compileRaw_exact _ coverSource).mp h),(compileRaw_exact _ coverFlip).mpr sat⟩

private def trace (f : CNF Nat) : Nat × Nat × Option Nat :=
  let b := extract (raw f)
  (b.length,(b.filter (privatePivot b)).length,(prepare (raw f)).map List.length)

#eval (trace PacketBarrier.Replay.source,trace PacketBarrier.Replay.flipped)

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Direct.Replay
