import ResidualLinearPacketSyndromeWedgeSourceSeeds

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.SourceSeeds.Replay

open Cslib.Logic.PL

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def shared : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)]]

def separate : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)]]

def raw : CNF Nat := [[(0,true),(1,true),(2,true)]]

private def even (a b c ref : Bool) : Prop := a + (b + (c + ref)) = 0

theorem shared_pair_cancels (a b c d ref : Bool) :
    even a b c ref → even a b d ref → c = d := by
  unfold even
  cases a <;> cases b <;> cases c <;> cases d <;> cases ref <;> decide

theorem false_gadget_parities (c d e f ref : Bool) :
    even c d e ref → even c e f ref → even d e f ref → mixed3 c d e →
      c = d ∧ c = f ∧ d = f ∧ e = ref ∧ c ≠ e := by
  unfold even mixed3
  cases c <;> cases d <;> cases e <;> cases f <;> cases ref <;> decide

#guard shadowSeeds shared == [((address shared 3,address shared 4),false)]
#guard (shadowSeeds separate).isEmpty

#guard
  let p := CNF.ExactOneGadget.forceFalseClauses 0 1 2 3
  let q := shadowSeeds p
  q.length == 4 && q.contains ((address p 0,address p 3),false) &&
    q.contains ((address p 1,address p 2),false) &&
    q.contains ((address p 1,address p 4),false) &&
    q.contains ((address p 2,address p 4),false)

#eval
  let p := intermediate raw
  (p.length,(portSeeds p).length)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.SourceSeeds.Replay
