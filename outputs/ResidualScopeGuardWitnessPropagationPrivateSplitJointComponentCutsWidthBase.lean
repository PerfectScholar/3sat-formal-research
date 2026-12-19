import ResidualScopeGuardWitnessPropagationPrivateSplitJointComponentCutsWidth

/-! A direct rejection by the binary frame uses only binary semantic inference. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

open Cslib.Logic.PL Cslib.Complexity Finset
open SemanticSupport

private def implication (l r : Literal Nat) : Fact Nat where
  scope := {l.1,r.1}
  holds a := a l.1 = l.2 → a r.1 = r.2
  equalOn same := by rw [same _ (by simp),same _ (by simp)]

private theorem implication_fits (l r : Literal Nat) :
    (implication l r).scope.card ≤ 2 := by
  change (insert l.1 ({r.1} : Finset Nat)).card ≤ 2
  exact (card_insert_le ..).trans (by simp)

private theorem derive_reach {f : CNF Nat} (width : RowBound f 2) {l r : Literal Nat}
    (h : Relation.ReflTransGen f.Implies l r) :
    Derivation (ClauseInputs f) 2 2 (implication l r) := by
  induction h with
  | refl =>
    exact .infer [] (by decide) (implication_fits ..) (by simp) (fun _ _ p => p)
  | tail _ edge ih =>
    obtain ⟨c,used,_,_,members⟩ := edge
    have one := infer_one (implication_fits _ _) (row_input width c used) (fun a yes phase => by
      obtain ⟨m,hm,hit⟩ := (Clause.eval_eq_true_iff a c).mp yes
      rcases members m hm with rfl | rfl
      · exact False.elim (((holds_negate a _).mp hit) phase)
      · exact hit)
    exact infer_two (implication_fits ..) ih one (fun _ before after phase => after (before phase))

theorem two_sat_refutation {f : CNF Nat} (width : RowBound f 2) (miss : TwoSAT.solve f = false) :
    Derivation (ClauseInputs f) 2 2 (clauseFact []) := by
  have unsat : ¬ f.Satisfiable := by
    intro model
    have yes := (TwoSAT.solve_eq_true_iff_mem f).mpr ⟨width,model⟩
    simp [miss] at yes
  obtain empty | ⟨v,hi,lo⟩ := (CNF.not_satisfiable_iff_of_width_le_two width).mp unsat
  · exact row_input width _ empty
  · apply infer_two empty_width (derive_reach width hi) (derive_reach width lo)
    intro a right left
    change (a v = true → a v = false) at right
    change (a v = false → a v = true) at left
    cases h : a v
    · simp [h] at left
    · simp [h] at right

theorem pin_refutation {f : CNF Nat} {l : Literal Nat}
    (width : RowBound f 2) (miss : GuardFactor.pin f l = false) :
    Derivation (ClauseInputs f) 2 3 (guard l.1 l.2 (clauseFact [])) := by
  have full : RowBound ([l] :: f) 2 := by
    intro c used
    rcases List.mem_cons.mp used with rfl | found
    · simp
    · exact width _ found
  apply guard_proof l.1 l.2 (two_sat_refutation full miss)
  rintro q ⟨c,used,rfl⟩ fits
  have guarded := (guard_width l.1 l.2 (clauseFact c)).trans (Nat.succ_le_succ fits)
  rcases List.mem_cons.mp used with rfl | found
  · refine .infer [] (by decide) guarded (by simp) (fun a _ phase => ?_)
    simpa [clauseFact,Clause.eval_cons,Literal.eval] using phase
  · have raw := row_input (fun r hr => (width r hr).trans (by decide : 2 ≤ 3)) c found
    exact infer_one guarded raw (fun _ model _ => model)

private theorem consume {f : CNF Nat} (r : Clause Nat) (bound : r.length ≤ 3)
    (proof : Derivation (ClauseInputs f) 2 3 (clauseFact r))
    (denials : ∀ l ∈ r, Derivation (ClauseInputs f) 2 3 (guard l.1 l.2 (clauseFact []))) :
    Derivation (ClauseInputs f) 2 3 (clauseFact []) := by
  induction r with
  | nil => exact proof
  | cons l tail ih =>
    have len : tail.length ≤ 3 := (Nat.le_succ _).trans bound
    apply ih len ?_ (fun x hx => denials x (List.mem_cons_of_mem _ hx))
    apply infer_two ((clause_width tail).trans len) proof (denials l List.mem_cons_self)
    intro a head neg
    change Clause.eval a (l :: tail) = true at head
    rw [Clause.eval_cons,Bool.or_eq_true] at head
    rcases head with yes | rest
    · exact False.elim (by simpa [clauseFact] using neg (by simpa [Literal.eval] using yes))
    · exact rest

private theorem frame_width (f : CNF Nat) : RowBound (GuardFactor.frame f) 2 :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

private theorem frame_rows (f : CNF Nat) : RowsFrom (ClauseInputs f) 3 (GuardFactor.frame f) :=
  fun r h => .input ⟨r,(List.mem_filter.mp h).1,rfl⟩
    ((clause_width r).trans ((frame_width f r h).trans (by decide)))

theorem frame_refutation {f : CNF Nat} (width : RowBound f 3) (got : GuardFactor.finish f = some false) :
    Derivation (ClauseInputs f) 2 3 (clauseFact []) := by
  cases h : GuardFactor.rest f with
  | nil =>
    have miss : TwoSAT.solve (GuardFactor.frame f) = false := by simpa [GuardFactor.finish,h] using got
    exact transfer_rows (by decide) (two_sat_refutation (frame_width f) miss) (frame_rows f)
  | cons r tail =>
    cases tail with
    | nil =>
      have miss : GuardFactor.tryWide (GuardFactor.frame f) r = false := by
        simpa [GuardFactor.finish,h] using got
      have used : r ∈ f := (List.mem_filter.mp (show r ∈ GuardFactor.rest f by simp [h])).1
      apply consume r (width r used) (row_input width r used)
      intro l hl
      have denied : GuardFactor.pin (GuardFactor.frame f) l = false :=
        Bool.eq_false_iff.mpr ((List.any_eq_false.mp miss) l hl)
      exact transfer_rows (by decide) (pin_refutation (frame_width f) denied) (frame_rows f)
    | cons s tail => simp [GuardFactor.finish,h] at got

theorem base_refutation {f : CNF Nat} (width : RowBound f 3) (got : base f = some false) :
    Derivation (ClauseInputs f) 2 3 (clauseFact []) := by
  by_cases hasEmpty : ([] : Clause Nat) ∈ f
  · exact row_input width _ hasEmpty
  · cases h : Unit.finish f with
    | none => exact frame_refutation width (by simpa [base,h] using got)
    | some bit =>
      have neg : bit = false := by simpa [base,h] using got
      subst bit
      by_cases accepted : f.all Peel.rowCheck && (Peel.core f).isEmpty
      · simp [Unit.finish,hasEmpty,accepted] at h
      · simp [Unit.finish,hasEmpty,accepted] at h

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width
