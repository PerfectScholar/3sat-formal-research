import ResidualPairClauseSignSplitScope
import ResidualHornOrientation
import ReplayLinearPacketCyclePair1639

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock.Orientation
  (decideHorn decideHorn_spec Renamable checks checks_exact rowChecks)

set_option maxHeartbeats 2700000
set_option maxRecDepth 15000

def connectedChord : Menus :=
  [(((0,1),true),((20,21),true)),
   (((1,2),true),((21,22),true)),
   (((2,3),true),((20,22),true)),
   (((0,3),false),((26,27),true)),
   (((10,11),true),((0,2),false))]

def selectorOf (ms : Menus) : CNF Nat := selector ms (blocksFor (Batch.fullBoard ms))

theorem swapped_chord_reoriented :
    decideHorn (selectorOf PairBatch.Replay.swappedChord) = some true := by
  let f := selectorOf PairBatch.Replay.swappedChord
  let a (v : Nat) := [2,3].contains v
  have renamable : Renamable f := ⟨a,(hornCheck_exact _).mp (by decide +kernel)⟩
  have sat : f.Satisfiable := ⟨a,by decide +kernel⟩
  exact (decideHorn_spec f true).mpr ⟨renamable,by simp [sat]⟩

theorem connected_board :
    let rows := Batch.fullBoard connectedChord
    let formula := selectorOf connectedChord
    rows.length = 3 ∧ layoutCheck rows (blocksFor rows) = true ∧
      formula.contains [(0,true),(1,true),(2,true),(3,true)] = true ∧
      formula.contains [(0,false),(1,false),(2,false)] = true := by
  decide +kernel

theorem connected_nonrenamable : ¬ Renamable (selectorOf connectedChord) := by
  rintro ⟨a,horn⟩
  have eval := (CNF.eval_eq_true_iff _ _).mp ((checks_exact a (selectorOf connectedChord)).mpr horn)
  have pos : [(0,true),(1,true),(2,true),(3,true)] ∈ selectorOf connectedChord :=
    List.contains_iff_mem.mp connected_board.2.2.1
  have neg : [(0,false),(1,false),(2,false)] ∈ selectorOf connectedChord :=
    List.contains_iff_mem.mp connected_board.2.2.2
  have test (c r : Clause Nat) (hc : c ∈ selectorOf connectedChord) (hr : r ∈ rowChecks c) :=
    eval r (List.mem_flatMap.mpr ⟨c,hc,hr⟩)
  have pos₁ := test _ [(0,true),(1,true)] pos (by decide)
  have pos₂ := test _ [(0,true),(2,true)] pos (by decide)
  have pos₃ := test _ [(1,true),(2,true)] pos (by decide)
  have neg₁ := test _ [(0,false),(1,false)] neg (by decide)
  have neg₂ := test _ [(0,false),(2,false)] neg (by decide)
  have neg₃ := test _ [(1,false),(2,false)] neg (by decide)
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;>
    simp_all [Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem connected_sat : (selectorOf connectedChord).Satisfiable :=
  ⟨bitAt [false,true],by decide +kernel⟩

theorem split_repeated_and_opposite :
    compile [[(7,true),(7,true),(3,false)],[(7,false),(3,true)]] ∈ PairedSAT := by
  apply (compile_paired_iff _).mpr
  exact ⟨by decide,⟨fun v => v == 3 || v == 7,by decide +kernel⟩⟩

theorem split_empty_clause : compile [[(7,true)],[]] ∉ PairedSAT := by
  intro h
  obtain ⟨_,a,held⟩ := (compile_paired_iff _).mp h
  have impossible := (CNF.eval_eq_true_iff _ _).mp held [] (by simp)
  cases impossible

#eval (decideHorn (selectorOf PairBatch.Replay.swappedChord),
  selectorOf connectedChord,decideHorn (selectorOf connectedChord))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit.Replay
