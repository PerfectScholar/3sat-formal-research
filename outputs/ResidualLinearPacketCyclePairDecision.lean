import ResidualLinearPacketCyclePair
import ResidualLinearPacketCycleBatchNative
import CslibFrontier.Computability.Complexity.Problems.HornSAT

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)

set_option maxHeartbeats 2100000

abbrev IndexedRow := Eqn × Nat

def touches (p q : IndexedRow) : Bool :=
  !(p.2 == q.2) && p.1.vars.any q.1.vars.contains

def emit (rows : List IndexedRow) (p : IndexedRow) : Option Block :=
  match rows.find? (touches p) with
  | none => some (p.1,none)
  | some q => if p.2 < q.2 then some (p.1,some q.1) else none

def blocksFor (rows : Equations) : List Block :=
  let tagged := rows.zipIdx
  tagged.filterMap (emit tagged)

def combinedNames (blocks : List Block) : List Nat := blocks.flatMap fun b => (scope b).dedup

def layoutCheck (rows : Equations) (blocks : List Block) : Bool :=
  let original := blocks.flatMap originals
  original.all rows.contains && rows.all original.contains && decide (combinedNames blocks).Nodup

theorem layoutCheck_exact {rows : Equations} {blocks : List Block} :
    layoutCheck rows blocks = true ↔ Layout rows blocks := by
  have unique : (combinedNames blocks).Nodup ↔
      blocks.Pairwise (fun b c => (scope b).Disjoint (scope c)) := by
    unfold combinedNames
    rw [List.nodup_flatMap]
    simp only [List.nodup_dedup,implies_true,true_and]
    apply List.Pairwise.iff
    intro b c
    simp only [Function.onFun,List.disjoint_left,List.mem_dedup]
  simp only [layoutCheck,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq,unique,Layout]
  constructor
  · rintro ⟨⟨left,right⟩,apart⟩
    exact ⟨fun r => ⟨left r,right r⟩,apart⟩
  · rintro ⟨same,apart⟩
    exact ⟨⟨fun r => (same r).mp,fun r => (same r).mpr⟩,apart⟩

def hornCheck (f : CNF Nat) : Bool := f.all fun c => decide ((c.filter Prod.snd).length ≤ 1)

theorem hornCheck_exact (f : CNF Nat) : hornCheck f = true ↔ f.IsHorn := by
  simp [hornCheck,CNF.IsHorn,Clause.IsHorn]

def solveSelector (f : CNF Nat) : Option Bool :=
  if hornCheck f then some (HornSAT.solve f)
  else if hornCheck f.flip then some (DualHornSAT.solve f)
  else none

theorem solveSelector_exact {f : CNF Nat} {v : Bool} (result : solveSelector f = some v) :
    v = true ↔ f.Satisfiable := by
  unfold solveSelector at result
  split at result
  · next horn =>
    rw [← Option.some.inj result,HornSAT.solve_eq_true_iff]
    exact and_iff_right ((hornCheck_exact f).mp horn)
  · split at result
    · next dual =>
      rw [← Option.some.inj result,DualHornSAT.solve_eq_true_iff]
      exact and_iff_right ((hornCheck_exact f.flip).mp dual)
    · cases result

def decideBoard (ps : Picks) (rows : Equations) : Option Bool :=
  let blocks := blocksFor rows
  if layoutCheck rows blocks then
    solveSelector (((consequences blocks).filter (fails (trueKeys ps))).map (ban ps))
  else none

def attempt (ms : Menus) : Option Bool :=
  if decide (allEdges ms).Nodup then decideBoard (Batch.catalogue ms) (Batch.fullBoard ms) else none

theorem attempt_exact {ms : Menus} {v : Bool} (result : attempt ms = some v) :
    (allEdges ms).Nodup ∧ (v = true ↔ ∃ bs a, Fits (select ms bs) a) := by
  unfold attempt at result
  split at result
  · next distinct =>
    have nd : (allEdges ms).Nodup := of_decide_eq_true distinct
    unfold decideBoard at result
    dsimp only at result
    split at result
    · next layout =>
      exact ⟨nd,(solveSelector_exact result).trans (selector_satisfiable nd (layoutCheck_exact.mp layout))⟩
    · cases result
  · cases result

def attemptThreeSAT (f : CNF Nat) : Option Bool := attempt (menusFor f)

theorem attemptThreeSAT_exact {f : CNF Nat} {v : Bool} (found : attemptThreeSAT f = some v) :
    v = true ↔ f ∈ ThreeSAT := by
  unfold attemptThreeSAT at found
  obtain ⟨nd,answer⟩ := attempt_exact found
  exact answer.trans ((exists_congr fun bs => (learn_none nd bs).symm).trans (learnThreeSAT_exact f))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch
