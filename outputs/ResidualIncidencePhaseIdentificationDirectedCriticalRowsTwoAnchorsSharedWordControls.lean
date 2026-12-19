import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSharedWord

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SharedWord.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 6500000

def seed : Rows :=
  [[(0,true),(2,true)],[(0,false),(1,true),(2,false)],
   [(1,false),(3,true)],[(0,false),(1,true),(3,false)]]

def overflow (target p q : Nat) : Rows :=
  [[(target,true),(p,true),(q,true)],[(p,true),(0,false),(target,false)],[(p,true),(0,false),(1,false)]]

def sample : Rows := seed ++ overflow 2 4 5 ++ overflow 3 6 7

def phase : Word := ((true,true),(false,true))

def query : Scope := ((0,1),phase)

theorem common_function :
    members (reports sample) (sample.vars.dedup) query = [2,3] := by
  exact beq_iff_eq.mp (by decide +kernel)

theorem individual_substitutions_overflow :
    fitsWidth sample ((2,0,1),phase) = false ∧ fitsWidth sample ((3,0,1),phase) = false :=
  ⟨by decide +kernel,by decide +kernel⟩

private def leftFree : Nat → Bool := fun v => [0,1,3,4,5,6,7].contains v
private def rightFree : Nat → Bool := fun v => [2,4,5,6,7].contains v
private def bothOff : Nat → Bool := fun v => [0,4,5,6,7].contains v

private theorem defeats {a : Nat → Bool} {r : Directed.Rule}
    (yes : sample.eval a = true) (no : sample.eval (Directed.move r a) = false) :
    ¬ Directed.Safe sample r := fun valid => Bool.false_ne_true (no.symm.trans (valid a yes))

theorem no_signed_copy_between_targets :
    (∀ s,¬ Directed.Safe sample (2,3,s)) ∧ (∀ s,¬ Directed.Safe sample (3,2,s)) := by
  constructor
  · intro s
    cases s
    · exact defeats (a := leftFree) (by decide +kernel) (by decide +kernel)
    · exact defeats (a := bothOff) (by decide +kernel) (by decide +kernel)
  · intro s
    cases s
    · exact defeats (a := rightFree) (by decide +kernel) (by decide +kernel)
    · exact defeats (a := bothOff) (by decide +kernel) (by decide +kernel)

def flipped : Rows :=
  (seed.take 3 ++ [[(0,false),(1,true),(3,true)]]) ++ overflow 2 4 5 ++ overflow 3 6 7

theorem sign_flip_forces_opposite_values (w : Word) :
    ¬ (Safe flipped ((2,0,1),w) ∧ Safe flipped ((3,0,1),w)) := by
  rintro ⟨left,right⟩
  let a : Nat → Bool := fun v => [0,3,4,5,6,7].contains v
  have source : flipped.eval a = true := by decide +kernel
  cases bit : readBit w true false with
  | false =>
    have yes := right a source
    change flipped.eval (Function.update a 3 (readBit w true false)) = true at yes
    rw [bit] at yes
    exact Bool.false_ne_true ((show flipped.eval (Function.update a 3 false) = false by
      decide +kernel).symm.trans yes)
  | true =>
    have yes := left a source
    change flipped.eval (Function.update a 2 (readBit w true false)) = true at yes
    rw [bit] at yes
    exact Bool.false_ne_true ((show flipped.eval (Function.update a 2 true) = false by
      decide +kernel).symm.trans yes)

theorem sign_flip_blocks_common_function :
    (words.filter fun w =>
      fits (masks (reports flipped) (2,0,1)) w && fits (masks (reports flipped) (3,0,1)) w) = [] := by
  exact beq_iff_eq.mp (by decide +kernel)

theorem automatic_scan_finds_group : (discover sample).isSome = true := by
  apply discover_complete (q := query) (by decide +kernel) (by decide +kernel)
  exact (congrArg List.length common_function).ge

theorem local_group_removes_target :
    (trial (reports sample) (sample.vars.dedup) query).isSome = true ∧
      (identify sample 2 [3]).vars.dedup.length + 1 = sample.vars.dedup.length ∧
      (identify sample 2 [3]).length = sample.length := by
  exact ⟨by simp [trial,common_function],by decide +kernel,(identify_size ..).1⟩

#eval discover sample
#eval TwoAnchors.solve sample

#print axioms common_function
#print axioms individual_substitutions_overflow
#print axioms no_signed_copy_between_targets
#print axioms sign_flip_forces_opposite_values
#print axioms sign_flip_blocks_common_function
#print axioms automatic_scan_finds_group
#print axioms local_group_removes_target

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SharedWord.Controls
