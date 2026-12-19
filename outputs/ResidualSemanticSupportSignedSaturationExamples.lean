import ResidualSemanticSupportSignedSaturationNative

namespace CanonicalResidual.SemanticSupport.SignedSaturation

open Cslib.Logic.PL

private def forbid (x y h : Nat) (a b : Bool) : CNF Nat :=
  [[(x,!a),(y,!b),(h,false)],[(x,!a),(y,!b),(h,true)]]
private def linked (x y h : Nat) : CNF Nat := forbid x y h false true ++ forbid x y (h+1) true false
private def delayed (x y z h : Nat) : CNF Nat :=
  [[(x,true),(z,true),(h,false)],[(y,true),(z,true),(h,true)],
   [(x,false),(z,false),(h+1,false)],[(y,false),(z,false),(h+1,true)]]
private def cascade : CNF Nat := linked 0 1 3 ++ delayed 0 1 2 5 ++
  [[(0,true),(7,true)],[(1,true),(7,true)],[(2,true),(7,true)]]

private def beforeDedup : CNF Nat :=
  [[(0,true),(2,true),(5,false)],[(0,true),(2,true),(5,true)],
   [(0,false),(2,false),(6,false)],[(0,false),(2,false),(6,true)],
   [(0,true),(7,true)],[(0,true),(7,true)],[(2,true),(7,true)]]

private def middle : CNF Nat :=
  [[(0,true),(2,true),(5,false)],[(0,true),(2,true),(5,true)],
   [(0,false),(2,false),(6,false)],[(0,false),(2,false),(6,true)],
   [(0,true),(7,true)],[(2,true),(7,true)]]

theorem delayed_edge_control :
    SignedFlood.edgeFor (SignedFlood.packet 1 cascade (0,2)) = none ∧
      SignedFlood.edgeFor (SignedFlood.packet 1 middle (0,2)) = some (0,2,true) := by
  decide +kernel

private theorem old_declines {f : CNF Nat} (base : ForcedFlood.solve 1 f = none)
    (fixed : FloodClosure.advance 1 f = f) : FloodClosure.solve 1 f = none := by
  simp [FloodClosure.solve,base,FloodClosure.saturate,Function.iterate_fixed fixed]

private theorem unary_keeps {f : CNF Nat} (unique : f.dedup = f)
    (fixed : FloodClosure.advance 1 f = f) : initial 1 f = f := by
  simp [initial,unique,FloodClosure.saturate,Function.iterate_fixed fixed]

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 35000 in
theorem rescan_control :
    SignedFlood.solve 1 cascade = none ∧
      (SignedFlood.prepare 1 cascade).length = 7 ∧
      advance 1 (initial 1 cascade) = middle ∧ middle.length = 6 ∧ advance 1 middle = [] ∧
      saturate 1 cascade = [] ∧ solve 1 cascade = some true := by
  have initialFixed : FloodClosure.advance 1 cascade = cascade := by decide +kernel
  have middleFixed : FloodClosure.advance 1 middle = middle := by decide +kernel
  have start := unary_keeps (by decide +kernel : cascade.dedup = cascade) initialFixed
  have middleUnique : middle.dedup = middle := by decide +kernel
  have mid := unary_keeps middleUnique middleFixed
  have rawFirst : SignedFlood.prepare 1 cascade = beforeDedup := by decide +kernel
  have cleaned : beforeDedup.dedup = middle := by decide +kernel
  have rawSecond : SignedFlood.prepare 1 middle = [] := by decide +kernel
  have old := old_declines (by decide +kernel : ForcedFlood.solve 1 cascade = none) initialFixed
  have rawFixed : FloodClosure.advance 1 beforeDedup = beforeDedup := by decide +kernel
  have oldMid := old_declines (by decide +kernel : ForcedFlood.solve 1 beforeDedup = none) rawFixed
  have prior : SignedFlood.solve 1 cascade = none := by simp [SignedFlood.solve,old,rawFirst,oldMid]
  have first : advance 1 (initial 1 cascade) = middle := by
    have less : beforeDedup.numVars < cascade.numVars := by decide
    rw [start]
    simp only [advance,rawFirst,less,↓reduceIte,cleaned]
    simpa only [initial,middleUnique] using mid
  have second : advance 1 middle = [] := by
    have less : CNF.numVars ([] : CNF Nat) < middle.numVars := by decide
    have zero : FloodClosure.saturate 1 ([] : CNF Nat) = [] := by decide
    simp [advance,rawSecond,less,zero]
  have stop : saturate 1 cascade = [] := by
    have budget : cascade.numVars = 6 + 2 := by decide
    have done : (advance 1)^[2] (initial 1 cascade) = [] := by
      change advance 1 (advance 1 (initial 1 cascade)) = []
      rw [first,second]
    have fixed : advance 1 ([] : CNF Nat) = [] := by decide
    rw [saturate,budget,Function.iterate_add_apply,done,Function.iterate_fixed fixed]
  have seven : (SignedFlood.prepare 1 cascade).length = 7 := congrArg List.length rawFirst
  refine ⟨prior,seven,first,rfl,second,stop,?_⟩
  rw [solve,prior,Option.orElse_none,stop]
  decide +kernel

end CanonicalResidual.SemanticSupport.SignedSaturation
