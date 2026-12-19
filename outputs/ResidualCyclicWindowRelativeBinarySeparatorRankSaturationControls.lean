import ResidualCyclicWindowRelativeBinarySeparatorRankSaturation

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.Saturation

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open AffineFrameConsequences (hull)

set_option maxRecDepth 41000
set_option maxHeartbeats 8000000

def linked (compatible : Bool) : AffineAbsorption.State :=
  ([⟨[0,1,2],true⟩,⟨[1,3,4],false⟩,⟨[0,5,6],compatible⟩,⟨[5,7,8],false⟩],
    [[(0,true),(1,true)],[(0,true),(2,true)],[(1,true),(3,true)],[(1,true),(4,true)],
      [(0,compatible),(5,true)],[(0,compatible),(6,true)],[(5,true),(7,true)],[(5,true),(8,true)]])

theorem linked_satisfiable : Satisfiable (linked true) := by
  let a (v : Nat) : Bool := ([0,1,2,3,5,6,7] : List Nat).contains v
  refine ⟨a,?_,by decide +kernel⟩
  simp [linked,AffineSystem.Holds,AffineEquation.Holds,a]
  decide +kernel

theorem linked_incompatible : ¬ Satisfiable (linked false) := by
  rintro ⟨a,aff,ordinary⟩
  have forced {v : Nat} {b : Bool} (row : [(0,b),(v,true)] ∈ (linked false).2)
      (off : a 0 ≠ b) : a v = true := by
    have yes := (CNF.eval_eq_true_iff ..).mp ordinary _ row
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl
    · exact (off hit).elim
    · exact hit
  cases bit : a 0
  · have one := forced (v := 1) (b := true) (by decide) (by simp [bit])
    have two := forced (v := 2) (b := true) (by decide) (by simp [bit])
    have h : (⟨[0,1,2],true⟩ : AffineEquation Nat).Holds a := aff _ (by decide)
    simp [AffineEquation.Holds,bit,one,two,Bool.zero_eq_false] at h
    exact (by decide +kernel : false + (true + (true + false)) ≠ true) h
  · have five := forced (v := 5) (b := false) (by decide) (by simp [bit])
    have six := forced (v := 6) (b := false) (by decide) (by simp [bit])
    have h : (⟨[0,5,6],false⟩ : AffineEquation Nat).Holds a := aff _ (by decide)
    simp [AffineEquation.Holds,bit,five,six,Bool.zero_eq_false] at h
    exact (by decide +kernel : true + (true + (true + false)) ≠ false) h

def linkedRankTwo (compatible : Bool) : AffineAbsorption.State :=
  ([⟨[0,1,2],true⟩,⟨[0,3,4],true⟩,⟨[1,5,6],false⟩,
      ⟨[0,7,8],compatible⟩,⟨[0,9,10],compatible⟩,⟨[7,11,12],false⟩],
    ([1,2,3,4].map fun v => [(0,true),(v,true)]) ++
      [[(1,true),(3,true)],[(1,true),(5,true)],[(1,true),(6,true)]] ++
      ([7,8,9,10].map fun v => [(0,compatible),(v,true)]) ++
      [[(7,true),(9,true)],[(7,true),(11,true)],[(7,true),(12,true)]])

private def trace (cap : Nat) (s : AffineAbsorption.State) : List (Option Nat) :=
  let order := [0,1,2,3]
  (order.foldl (fun data _ =>
    let head := (pick cap s data.1).map Prod.fst
    (step cap s data.1,data.2 ++ [head])) (s,[])).2

#eval ([true,false] : List Bool).map fun expected =>
  let s := linked expected
  let swept := sweep 1 s
  let final := run 1 s
  (expected,candidates s,(pick 1 s swept).map Prod.fst, trace 1 s,
    ComponentRank.solveParts 1 swept (hull swept.2),
    ComponentRank.solveParts 1 final (hull final.2), (pick 1 s final).isNone)

#eval ([true,false] : List Bool).map fun expected =>
  let s := linkedRankTwo expected
  let swept := sweep 2 s
  let final := run 2 s
  (expected,(pick 2 s swept).map Prod.fst,
    ComponentRank.solveParts 2 swept (hull swept.2),
    ComponentRank.solveParts 2 final (hull final.2), (pick 2 s final).isNone)

#print axioms linked_satisfiable
#print axioms linked_incompatible

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.Saturation
