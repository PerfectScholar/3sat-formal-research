import ResidualLinearPacketForestCover
import ResidualPairClauseCycleMenus
import ReplayLinearPacketCyclePair1639

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.ForestSelect.Replay

open Cslib.Logic.PL Cslib.Complexity
open PairBatch.SignSplit.Graph (MenuModel Hit menuModel_exact)

set_option maxHeartbeats 5300000
set_option maxRecDepth 18500

def denseNegative : Menus :=
  [(((0,1),false),((0,2),false)),
   (((0,3),false),((1,3),false)),
   (((0,4),false),((2,3),true)),
   (((1,2),false),((2,4),true)),
   (((1,4),true),((3,4),true))]

def densePositive : Menus := denseNegative.map fun m => ((m.1.1,false),(m.2.1,false))

theorem dense_same_edges : allEdges densePositive = allEdges denseNegative := rfl

theorem dense_positive_satisfiable : ∃ bs p,Fits (select densePositive bs) p := by
  have good : MenuModel densePositive (fun _ => false) := by
    intro m hm
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hm
    exact Or.inl rfl
  obtain ⟨bs,fit⟩ := (menuModel_exact _ _).mp good
  exact ⟨bs,fun _ => false,fit⟩

theorem dense_negative_unsatisfiable : ¬ ∃ bs p,Fits (select denseNegative bs) p := by
  rintro ⟨bits,p,fit⟩
  let a := readGround p
  have live := (menuModel_exact _ _).mpr ⟨bits,fit⟩
  have atOrigin (m : Menu) (hm : m ∈ denseNegative) : Hit (ground a) m.1 ∨ Hit (ground a) m.2 := by
    simpa only [Hit,a,edgeBit_ground_readGround] using live m hm
  have c1 := atOrigin (((0,1),false),((0,2),false)) (by simp [denseNegative])
  have c2 := atOrigin (((0,3),false),((1,3),false)) (by simp [denseNegative])
  have c3 := atOrigin (((0,4),false),((2,3),true)) (by simp [denseNegative])
  have c4 := atOrigin (((1,2),false),((2,4),true)) (by simp [denseNegative])
  have c5 := atOrigin (((1,4),true),((3,4),true)) (by simp [denseNegative])
  simp only [Hit,edgeBit,ground] at c1 c2 c3 c4 c5
  cases h1 : a 0 <;> cases h2 : a 1 <;> cases h3 : a 2 <;> cases h4 : a 3 <;> simp_all

theorem dense_positive_short : optionRank (bundle densePositive (indices densePositive)) = 4 := by
  rw [full_bundle_rank (by decide +kernel),dense_same_edges]
  decide +kernel

theorem dense_negative_short : optionRank (bundle denseNegative (indices denseNegative)) = 4 := by
  rw [full_bundle_rank (by decide +kernel)]
  decide +kernel

theorem dense_no_forest : ¬ ForestSelection densePositive ∧ ¬ ForestSelection denseNegative := by
  constructor
  · intro found
    have need := rank_necessary found (indices densePositive) (by rfl)
    rw [dense_positive_short] at need
    exact (show ¬ (5 ≤ 4) by decide) need
  · intro found
    have need := rank_necessary found (indices denseNegative) (by rfl)
    rw [dense_negative_short] at need
    exact (show ¬ (5 ≤ 4) by decide) need

theorem three_overlap_admitted : coverAttempt PairBatch.Replay.threeOverlapping = some true := by
  decide +kernel

theorem three_overlap_old_layout_fails :
    let rows := Batch.fullBoard PairBatch.Replay.threeOverlapping
    PairBatch.layoutCheck rows (PairBatch.blocksFor rows) = false :=
  PairBatch.Replay.three_overlapping_declined.1

#eval (attempt PairBatch.Replay.threeOverlapping,coverAttempt PairBatch.Replay.threeOverlapping,
  (deficitMenus densePositive).card,optionRank (bundle densePositive (deficitMenus densePositive)),
  (deficitMenus denseNegative).card,optionRank (bundle denseNegative (deficitMenus denseNegative)))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.ForestSelect.Replay
