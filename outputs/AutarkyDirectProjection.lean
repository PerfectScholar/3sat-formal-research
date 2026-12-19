import AutarkyPreparedProjection

/-! Use saturation directly after rejecting malformed or empty-clause inputs. -/
namespace AutarkyConflictSearch

open AutarkyWidth Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

def nonemptyWidthThree (f : CNF Nat) : Bool :=
  f.all fun c => decide (0 < c.length) && decide (c.length ≤ 3)

theorem nonemptyWidthThree_iff (f : CNF Nat) :
    nonemptyWidthThree f = true ↔ (∀ c ∈ f, c ≠ []) ∧ (∀ c ∈ f, c.length ≤ 3) := by
  simp only [nonemptyWidthThree, List.all_eq_true, List.length_pos_iff, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩,
    fun ⟨nonempty, width⟩ c hc => ⟨nonempty c hc, width c hc⟩⟩

theorem nonemptyWidthThree_poly : ComputableInPolyTime nonemptyWidthThree encCNF encBool := by
  unfold nonemptyWidthThree
  fun_prop

def directProjectionThreeSAT (f : CNF Nat) : Bool :=
  if nonemptyWidthThree f then
    let g := saturate f
    projectionAutarkyWith g (chargedPreparedProjection g)
  else false

theorem directProjectionThreeSAT_correct (f : CNF Nat) :
    directProjectionThreeSAT f = true ↔ f ∈ ThreeSAT := by
  cases ok : nonemptyWidthThree f with
  | false =>
    have noSat : f ∉ ThreeSAT := by
      intro yes
      obtain ⟨width, value, model⟩ := yes
      have nonempty (c : Clause Nat) (hc : c ∈ f) : c ≠ [] := by
        rintro rfl
        have emptyModel := (CNF.eval_eq_true_iff _ _).mp model [] hc
        simp [Clause.eval] at emptyModel
      have yes := (nonemptyWidthThree_iff f).mpr ⟨nonempty, width⟩
      rw [ok] at yes
      contradiction
    simp [directProjectionThreeSAT, ok, noSat]
  | true =>
    obtain ⟨nonempty, width⟩ := (nonemptyWidthThree_iff f).mp ok
    have sound {a b : Finset Nat} (accept : (chargedPreparedProjection (saturate f) a b).1 = true) :
        Feasible (saturate f) a → Feasible (saturate f) b :=
      preparedProjectionCheck_feasible ((chargedPreparedProjection_answer _ _ _).symm ▸ accept)
    unfold directProjectionThreeSAT
    simp only [ok, ite_true]
    rw [projectionAutarkyWith_correct _ _ (@sound), saturate_exists_iff f nonempty]
    exact ⟨fun sat => ⟨width, sat⟩, fun member => member.2⟩

theorem directProjection_input_size (f : CNF Nat) :
    (saturate f).length = f.length + 2 + 6 * f.numVars := saturate_size f

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.nonemptyWidthThree_poly
#print axioms AutarkyConflictSearch.directProjectionThreeSAT_correct
