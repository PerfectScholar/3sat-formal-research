import ResidualCyclicWindowRelativeBinaryFrameClosureEntry
import ResidualCyclicWindowRelativeBinarySharedSupportControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.FrameClosure

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open ScopeConsistency (parityRows)
open RelativeBinary (prepare labels)

set_option maxHeartbeats 14500000
set_option maxRecDepth 40000

private def twoTurns : AffineAbsorption.State :=
  ([⟨[1,2,3,4],true⟩,⟨[0,2,3,5],false⟩,⟨[0,3,5],true⟩],
    [[(0,true),(2,true)],[(5,true),(5,false)],[(1,false),(2,false)],
      [(0,false),(3,false)],[(5,true),(2,true)],[(4,true),(5,false)]])

private def readAt (j : Job) (n : Nat) : Option Bool :=
  AffineFrameRankOne.check (AffineFrameConsequences.hull (frame j.1.2 ((step j)^[n] [])),j.1.1)

theorem two_turns_required :
    readAt (package twoTurns) 0 = none ∧ readAt (package twoTurns) 1 = none ∧
      readAt (package twoTurns) 2 = some true := by
  constructor
  · decide +kernel
  constructor <;> decide +kernel

private def pairGuide : Rows := [⟨[0,1,2],true⟩,⟨[3,4,5],true⟩]

private def cross : CNF Nat :=
  ([0,1,2] : List Nat).flatMap fun x => ([3,4,5] : List Nat).map fun y => [(x,false),(y,false)]

theorem cross_sat : Satisfiable (pairGuide,cross.take 8) := by
  refine ⟨fun v => ([2,5] : List Nat).contains v,?_,by decide +kernel⟩
  simp [AffineSystem.Holds,AffineEquation.Holds,pairGuide]
  decide +kernel

theorem cross_unsat : ¬ Satisfiable (pairGuide,cross) := by
  rintro ⟨a,model,ordinary⟩
  have charged (ns : List Nat) (h : (⟨ns,true⟩ : AffineEquation Nat).Holds a) :
      ∃ v ∈ ns,a v = true := by
    by_contra! absent
    have allFalse : ns.map a = ns.map (fun _ => false) := List.map_congr_left fun v hv => by
      cases h : a v
      · rfl
      · exact (absent v hv h).elim
    have zero (ls : List Nat) : (ls.map (fun _ => false)).sum = false := by
      induction ls <;> simp_all [Bool.zero_eq_false]
    change (ns.map a).sum = true at h
    rw [allFalse,zero] at h
    cases h
  obtain ⟨x,hx,ax⟩ := charged [0,1,2] (model _ (by simp [pairGuide]))
  obtain ⟨y,hy,ay⟩ := charged [3,4,5] (model _ (by simp [pairGuide]))
  have inside : [(x,false),(y,false)] ∈ cross :=
    List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem hy⟩
  have row := (CNF.eval_eq_true_iff ..).mp ordinary _ inside
  simp [Clause.eval_cons,Literal.eval,ax,ay] at row

theorem cross_stays_open :
    solveMixed (pairGuide,cross) = none ∧ solveMixed (pairGuide,cross.take 8) = none := by
  constructor <;> decide +kernel

private def source : CNF Nat :=
  parityRows 0 1 2 false ++ [[(0,true),(3,true)],[(1,true),(4,true)],[(2,true),(5,true)]]

#eval let j := package twoTurns
  (([0,1,2] : List Nat).map (readAt j),close j,solveMixed twoTurns)

#eval let ts := ProjectedAffine.close (ScopeConsistency.tables source)
  let g := ProjectedAffine.guide ts
  let p := prepare g ts
  let ns := labels ts
  (SharedSupport.possible g p ns,SharedSupport.choose g p ns,newAttempt g p ns)

#eval (solveMixed (pairGuide,cross),solveMixed (pairGuide,cross.take 8))

#print axioms two_turns_required
#print axioms cross_sat
#print axioms cross_unsat
#print axioms cross_stays_open

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.FrameClosure
