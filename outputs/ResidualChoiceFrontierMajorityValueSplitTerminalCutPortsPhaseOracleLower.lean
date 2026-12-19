import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsPhaseOracleInputs
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsMixedEquality

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide

/-- Constant phases have a known answer. All other phases ask for their normalized bit. -/
noncomputable def phaseKey {k : Nat} (p : Phase (k+1)) : Option (Optional k) := by
  classical
  exact if h : tailPhase p ≠ (fun _ => false) then some ⟨tailPhase p,h⟩ else none

def decodeBit (key : α → Option β) (bits : β → Bool) (p : α) : Bool :=
  (key p).elim true bits

theorem relation_via_phaseKey {k : Nat} (bits : Optional k → Bool) (p : Phase (k+1)) :
    relation bits p = decodeBit phaseKey bits p := by
  classical
  by_cases h : tailPhase p ≠ (fun _ => false) <;> simp [relation,decodeBit,phaseKey,h]

namespace Probes

def dropConstants (key : α → Option β) : Tree α → Tree β
  | .answer value => .answer value
  | .ask phase no yes =>
      match key phase with
      | none => dropConstants key yes
      | some w => .ask w (dropConstants key no) (dropConstants key yes)

theorem dropConstants_run (key : α → Option β) (bits : β → Bool) (tree : Tree α) :
    run bits (dropConstants key tree) = run (decodeBit key bits) tree := by
  induction tree with
  | answer b => rfl
  | ask phase no yes onNo onYes =>
    cases c : key phase with
    | none => simpa [dropConstants,c,run,decodeBit] using onYes
    | some w => cases flag : bits w <;> simp [dropConstants,c,run,decodeBit,flag,onNo,onYes]

theorem dropConstants_trace (key : α → Option β) (bits : β → Bool) (tree : Tree α) :
    trace bits (dropConstants key tree) = (trace (decodeBit key bits) tree).filterMap key := by
  induction tree with
  | answer b => rfl
  | ask phase no yes onNo onYes =>
    cases c : key phase with
    | none => simpa [dropConstants,c,trace,decodeBit] using onYes
    | some w => cases flag : bits w <;> simp [dropConstants,c,trace,decodeBit,flag,onNo,onYes]

end Probes

theorem canonical_phase_lower {k : Nat} [DecidableEq (Optional k)] (tree : Probes.Tree (Optional k))
    (correct : ∀ c, Probes.run (bitsFor c) tree = true ↔ Pinned (queryFor c)) :
    2^k-1 ≤ (Probes.trace Probes.zero tree).length := by
  have zeroAnswer : Probes.run Probes.zero tree = false := by
    apply Bool.eq_false_iff.mpr
    intro saysYes
    have witness := (queryFor_exact (none : Option (Optional k))).mp ((correct none).mp saysYes)
    simp [bitsFor,Probes.zero] at witness
  have oneAnswer (w : Optional k) : Probes.run (Probes.single w) tree = true :=
    (correct (some w)).mpr ((queryFor_exact (some w)).mpr ⟨w,by simp [bitsFor,Probes.single]⟩)
  simpa only [optional_count] using Probes.query_lower tree zeroAnswer oneAnswer

theorem raw_phase_lower {k : Nat} [DecidableEq (Optional k)] (tree : Probes.Tree (Phase (k+1)))
    (correct : ∀ c, Probes.run (relation (bitsFor c)) tree = true ↔ Pinned (queryFor c)) :
    2^k-1 ≤ (Probes.trace (relation (Probes.zero : Optional k → Bool)) tree).length := by
  let reduced := Probes.dropConstants phaseKey tree
  have reinterpreted (bits : Optional k → Bool) : decodeBit phaseKey bits = relation bits :=
    funext (fun p => (relation_via_phaseKey bits p).symm)
  have checks (c : Option (Optional k)) :
      Probes.run (bitsFor c) reduced = true ↔ Pinned (queryFor c) := by
    dsimp only [reduced]
    rw [Probes.dropConstants_run,reinterpreted]
    exact correct c
  have lower := canonical_phase_lower reduced checks
  dsimp only [reduced] at lower
  rw [Probes.dropConstants_trace,reinterpreted] at lower
  exact lower.trans (List.length_filterMap_le ..)

noncomputable def phaseScan (k : Nat) : Probes.Tree (Phase (k+1)) :=
  Probes.scan ((Finset.univ : Finset (Optional k)).toList.map reference)

theorem phaseScan_correct {k : Nat} [DecidableEq (Optional k)] (c : Option (Optional k)) :
    Probes.run (relation (bitsFor c)) (phaseScan k) = true ↔ Pinned (queryFor c) := by
  classical
  rw [phaseScan,Probes.scan_exact,queryFor_exact]
  constructor
  · rintro ⟨a,listed,used⟩
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp listed
    exact ⟨w,(relation_independent (bitsFor c) w).symm.trans used⟩
  · rintro ⟨w,found⟩
    exact ⟨reference w,List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ _)),
      (relation_independent (bitsFor c) w).trans found⟩

theorem phaseScan_upper {k : Nat} (bits : Optional k → Bool) :
    (Probes.trace (relation bits) (phaseScan k)).length ≤ 2^k-1 := by
  have bound := Probes.scan_trace_length (relation bits) ((Finset.univ : Finset (Optional k)).toList.map reference)
  simpa only [phaseScan,List.length_map,Finset.length_toList,Finset.card_univ,optional_count] using bound

theorem queryFor_yes {k : Nat} [DecidableEq (Optional k)] (c : Option (Optional k)) :
    Pinned (queryFor c) ↔ c.isSome = true := by
  rw [queryFor_exact]
  cases c with
  | none => simp [bitsFor,Probes.zero]
  | some w =>
    simp [bitsFor,Probes.single]

theorem explicit_family_solver {k : Nat} (c : Option (Optional k)) :
    solveEqualities (bodyFor c,List.range (k+1)) = some c.isSome := by
  classical
  have tag : equalities (bodyFor c) = true := (equalities_exact _).mpr (bodyFor_equalities c)
  let ports := List.range (k+1)
  let b := splitComponents (toEdges (bodyFor c)) ports
  have hit : solveEqualities (bodyFor c,ports) = some b := by simp [solveEqualities,tag,b]
  have p : Pinned (queryFor c) ↔ Mixed (bodyFor c) ports :=
    withMixed_exact (by simp) (fun _ h => List.mem_range.mp h) (bodyFor_names c)
  have exactAnswer : b = c.isSome := Bool.eq_iff_iff.mpr
    ((solveEqualities_sound hit).trans (p.symm.trans (queryFor_yes c)))
  rw [← exactAnswer]
  exact hit

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide
