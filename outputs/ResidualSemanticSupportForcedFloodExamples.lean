import ResidualSemanticSupportForcedFloodNative

namespace CanonicalResidual.SemanticSupport.ForcedFlood

open Cslib.Logic.PL

theorem guards_length (k : Nat) (f : CNF Nat) : (guards (plans k f)).length ≤ 2 * f.numVars + 1 := by
  let rows : CNF Nat := [] :: (f.distinctVars.map fun v => [(v,false)]) ++
    (f.distinctVars.map fun v => [(v,true)])
  have sub : (guards (plans k f)).toFinset ⊆ rows.toFinset := by
    intro r hr
    apply List.mem_toFinset.mpr
    rcases guard_row_kind (List.mem_toFinset.mp hr) with empty | ⟨⟨v,b⟩,active,rfl⟩
    · simp [rows,empty]
    · cases b
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem active))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem active))
  have size : rows.length = 2 * f.numVars + 1 := by
    simp [rows,CNF.length_distinctVars,Nat.two_mul,Nat.add_comm]
  have distinct : (guards (plans k f)).Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup distinct]
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans size.le)

theorem prepare_rows (k : Nat) (f : CNF Nat) : (prepare k f).length ≤ f.length + (2 * f.numVars + 1) := by
  unfold prepare finish
  rw [List.length_append]
  exact Nat.add_le_add (List.filter_sublist (l := f)).length_le (guards_length k f)

private def incompatible : CNF Nat := [[(0,true)],[(1,true)],[(0,false),(1,false)]]

private def unguardedMerge (k : Nat) (f : CNF Nat) : CNF Nat :=
  let qs := plans k f
  TwoTerminal.outsideRows f (qs.flatMap Prod.fst) ++ guards qs

theorem overlap_counterexample :
    (unguardedMerge 1 incompatible).eval (fun _ => false) = true ∧
      ¬ incompatible.Satisfiable ∧ (prepare 1 incompatible).length = 5 := by
  have contradiction : Probe.scan 2 incompatible = true := by decide +kernel
  exact ⟨by decide +kernel,Probe.scan_sound contradiction,by decide +kernel⟩

private def impose (sign : Bool) (x y : Nat) : CNF Nat :=
  [[(0,sign),(x,false),(y,false)],[(0,sign),(x,false),(y,true)],
   [(0,sign),(x,true),(y,false)],[(0,sign),(x,true),(y,true)]]

private def conflictingPhases : CNF Nat := impose true 1 2 ++ impose false 3 4

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16000 in
theorem opposite_phase_control :
    NeutralFlood.prepare 2 conflictingPhases = conflictingPhases ∧
      NeutralFlood.solve 2 conflictingPhases = none ∧
      (prepare 2 conflictingPhases).length = 2 ∧
      (prepare 2 conflictingPhases).contains [(0,true)] = true ∧
      (prepare 2 conflictingPhases).contains [(0,false)] = true ∧
      solve 2 conflictingPhases = some false := by
  have prior : PairComponents.Barrier.solveWithDedup conflictingPhases = none := by decide +kernel
  have stays : NeutralFlood.prepare 2 conflictingPhases = conflictingPhases := by decide +kernel
  have old : NeutralFlood.solve 2 conflictingPhases = none := by
    simp [NeutralFlood.solve,prior,stays]
  have summaries : prepare 2 conflictingPhases = [[(0,true)],[(0,false)]] ∨
      prepare 2 conflictingPhases = [[(0,false)],[(0,true)]] := by decide +kernel
  refine ⟨stays,old,?_⟩
  rw [solve,old,Option.orElse_none,reducedAttempt]
  rcases summaries with eq | eq <;> rw [eq] <;> decide +kernel

theorem single_phase_control : prepare 2 (impose true 1 2) = [[(0,true)]] := by decide +kernel

end CanonicalResidual.SemanticSupport.ForcedFlood
