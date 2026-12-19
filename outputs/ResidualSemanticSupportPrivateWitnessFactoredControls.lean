import ResidualSemanticSupportPrivateWitnessFactoredEntry
import ResidualSemanticSupportPrivateWitnessLargeControls

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Factored.Controls

open Cslib.Logic.PL
open TwoTerminal (Names)

set_option maxHeartbeats 2900000
set_option maxRecDepth 21000

private abbrev hard := Large.Controls.frustrated

def hornSide : CNF Nat :=
  [[(8,true)],[(8,false),(9,true)]]

def phasePair : CNF Nat := [[(0,false),(1,true)],[(0,true),(1,false)]] ++ hard ++ hornSide

def phaseReq : TableInput := (phasePair,([0],[1,2,3,8,9]))

def stats (req : TableInput) : Nat × Nat × Nat :=
  let p := plan (keys req)
  (p.length,(p.flatMap Prod.snd).length,(blockKeys p).length)

def repeatedPlan : Plan :=
  let positive : CNF Nat := [[(1,true)]] ++ hard
  let negative : CNF Nat := [[(1,false)]] ++ hard
  [(positive ++ hornSide,[positive,hornSide]),(negative ++ hornSide,[negative,hornSide])]

theorem overlap_count :
    (repeatedPlan.length,(repeatedPlan.flatMap Prod.snd).length,(blockKeys repeatedPlan).length) =
      (2,4,3) := by decide +kernel

private theorem renamable_subset {g f : CNF Nat} (sub : g ⊆ f)
    (ok : PhaseJoin.Cofactor.HornBlock.Orientation.Renamable f) :
    PhaseJoin.Cofactor.HornBlock.Orientation.Renamable g := by
  obtain ⟨mask,horn⟩ := ok
  refine ⟨mask,?_⟩
  intro r hr
  obtain ⟨row,seen,rfl⟩ := List.mem_map.mp hr
  exact horn _ (List.mem_map_of_mem (sub seen))

private theorem impossible_orientation {g : CNF Nat}
    (no : ¬ PhaseJoin.Cofactor.HornBlock.Orientation.Renamable g) : Large.orient g = none := by
  cases h : Large.orient g with
  | none => rfl
  | some mask => exact (no ⟨mask.contains,Large.orient_sound h⟩).elim

theorem old_make_none_for_key {req : TableInput} {g : CNF Nat} {k : Nat}
    (used : g ∈ keys req) (wide : Large.binary g = false)
    (nonHorn : ¬ PhaseJoin.Cofactor.HornBlock.Orientation.Renamable g)
    (big : k < g.distinctVars.length) : Large.make k req = none := by
  let fs := keys req
  have noShared : Large.orient fs.flatten = none :=
    impossible_orientation (fun yes => nonHorn (renamable_subset
      (fun _ h => List.mem_flatten.mpr ⟨g,used,h⟩) yes))
  have noLocal : Large.dispatch k none g = none := by
    simp [Large.dispatch,Large.localQuery,wide,impossible_orientation nonHorn,Nat.not_le_of_lt big]
  have missing : (Large.save k none fs).length ≠ fs.length := by
    intro full
    have equal : fs.filter (fun g => (Large.dispatch k none g).isSome) = fs := by
      apply List.filter_sublist.eq_of_length
      rw [← Large.save_keys,List.length_map,full]
    have known : g ∈ fs.filter (fun g => (Large.dispatch k none g).isSome) := equal.symm ▸ used
    have h := (List.mem_filter.mp known).2
    simp [noLocal] at h
  unfold Large.make
  change (if (Large.save k (Large.orient fs.flatten) fs).length = fs.length
    then some (req,Large.save k (Large.orient fs.flatten) fs) else none) = none
  simp [noShared,missing]

private def blockingKey : CNF Nat := slice phaseReq.2.2 [] phaseReq.1

theorem old_full_table_declines : Large.make 3 phaseReq = none := by
  have used : blockingKey ∈ keys phaseReq := by
    exact List.mem_dedup.mpr (List.mem_map_of_mem (by decide +kernel :
      [] ∈ PairProjectionSupport.masks 3 phaseReq.2.1))
  have subset : hard ⊆ blockingKey := by
    have gate : hard.all (fun r => blockingKey.contains r) = true := by decide +kernel
    exact fun r hr => List.contains_iff_mem.mp (List.all_eq_true.mp gate r hr)
  have hardNo : ¬ PhaseJoin.Cofactor.HornBlock.Orientation.Renamable hard := by
    intro yes
    have found : (solveBlock 0 hard).isSome = true := solve_block_total (Or.inr (Or.inl yes))
    have old := Large.Controls.unknown_separate_from_unsat.1
    simp [solveBlock,old] at found
  exact old_make_none_for_key used (by decide +kernel) (fun yes => hardNo (renamable_subset subset yes))
    (by decide +kernel)

/-- info: true -/
#guard_msgs in
#eval (stats phaseReq == (2,4,3)) && (make 3 phaseReq).isSome

def binarySqueeze (unsat : Bool) : CNF Nat :=
  [[(8,true),(9,true)],[(8,false),(9,true)],[(8,true),(9,false)],[(8,!unsat),(9,false)]]

def mixed (unsat : Bool) : CNF Nat := hard ++ binarySqueeze unsat

theorem opposite_sign_model : (mixed false).eval ([3,8,9] : Names).contains = true := by
  decide +kernel

/-- info: true -/
#guard_msgs in
#eval (solveBlock 0 hard).isNone &&
  assemble ((blocks (mixed true)).map (solveBlock 0)) == some none

/-- info: true -/
#guard_msgs in
#eval (assemble ((blocks (mixed false)).map (solveBlock 0))).isNone

/-- info: true -/
#guard_msgs in
#eval assemble ((blocks ([[]] ++ hard)).map (solveBlock 0)) == some none

theorem single_block_coverage (k : Nat) (f : CNF Nat) (one : blocks f = [f]) :
    (assemble ((blocks f).map (solveBlock k))).isSome = (Large.localQuery k f).isSome := by
  rw [one]
  cases h : Large.localQuery k f with
  | none => simp [solveBlock,h,assemble,chooseWord]
  | some r => cases r <;> simp [solveBlock,h,assemble,chooseWord]

def source : CNF Nat :=
  [[(0,true),(12,true)],[(0,true),(12,false)],[(0,true),(1,true),(8,true)],
   [(0,false),(8,true),(12,true)]] ++ hard ++ hornSide

def sourceRegion : Region := ([0],[12,1,8,3,2,9])

/-- info: true -/
#guard_msgs in
#eval ((regionQuery 3 source sourceRegion).map summary) == some [[(0,true)]]

/-- info: true -/
#guard_msgs in
#eval (reduce 3 source).any (fun answer =>
  answer.2.1.2.1 == [0] && answer.2.1.2.2.length == 6 &&
  answer.1 == [[(0,true)]] &&
  (lift answer.2 [0]).any (fun ns => source.eval ns.contains))

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Factored.Controls
