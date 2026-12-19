
import DirectCoverageExact

/-! A local monotone fan-out for any finite conflict graph. Each use of an
original selection bit gets a private copy. Copies are connected only by forward
implications; old positive rows need not be rewritten. -/
namespace CanonicalResidual.Coverage.ConflictFanout

open Cslib.Logic.PL ConflictTransversal

abbrev Edge := Nat × Nat
abbrev Tails := Nat → Nat

def stepRows (b : Nat) (t : Tails) (e : Edge) : CNF Nat :=
  [[(t e.1,false),(b,true)],[(t e.2,false),(b+1,true)],[(b,false),(b+1,false)]]

def next (b : Nat) (t : Tails) (e : Edge) : Tails :=
  Function.update (Function.update t e.1 b) e.2 (b+1)

def route (b : Nat) (t : Tails) : List Edge → CNF Nat
  | [] => []
  | e::es => stepRows b t e ++ route (b+2) (next b t e) es

def Scoped (k : Nat) (es : List Edge) : Prop :=
  ∀ e ∈ es, e.1 < k ∧ e.2 < k ∧ e.1 ≠ e.2

def Old (k b : Nat) (t : Tails) : Prop :=
  ∀ v < k, t v < b

def ExactOn (k : Nat) (a w : Nat → Bool) (t : Tails) : Prop :=
  ∀ v < k, w (t v) = a v

def Carries (k : Nat) (a w : Nat → Bool) (t : Tails) : Prop :=
  ∀ v < k, a v = true → w (t v) = true

theorem next_left {b : Nat} {t : Tails} {e : Edge} (apart : e.1 ≠ e.2) :
    next b t e e.1 = b := by simp [next,Function.update_of_ne apart]

theorem next_right (b : Nat) (t : Tails) (e : Edge) :
    next b t e e.2 = b+1 := by simp [next]

theorem next_other {b : Nat} {t : Tails} {e : Edge} {v : Nat}
    (h₁ : v ≠ e.1) (h₂ : v ≠ e.2) : next b t e v = t v := by
  simp [next,Function.update_of_ne h₁,Function.update_of_ne h₂]

theorem next_old {k b : Nat} {t : Tails} {e : Edge}
    (old : Old k b t) (apart : e.1 ≠ e.2) : Old k (b+2) (next b t e) := by
  intro v hv
  by_cases l : v = e.1
  · subst v
    rw [next_left apart]
    omega
  · by_cases r : v = e.2
    · subst v
      rw [next_right]
      omega
    · rw [next_other l r]
      have yes := old v hv
      omega

theorem step_exact (b : Nat) (t : Tails) (e : Edge) (w : Nat → Bool) :
    (stepRows b t e).eval w = true ↔
      (w (t e.1) = true → w b = true) ∧
      (w (t e.2) = true → w (b+1) = true) ∧ (w b = true → w (b+1) = false) := by
  simp only [stepRows,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
    Literal.eval,beq_iff_eq,Bool.or_false,Bool.and_true,Bool.or_eq_true,Bool.and_eq_true,
    Bool.eq_false_iff]
  tauto

private theorem preserve_step {k b : Nat} {t : Tails} {e : Edge}
    (old : Old k b t) (inScope : e.1 < k ∧ e.2 < k) {w u : Nat → Bool}
    (same : ∀ v < b+2, w v = u v) :
    (stepRows b t e).eval w = (stepRows b t e).eval u := by
  apply CNF.eval_congr
  intro v used
  have x := old _ inScope.1
  have y := old _ inScope.2
  have listed : v ∈ [t e.1,b,t e.2,b+1,b,b+1] := by
    exact used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h | h | h | h <;> exact same v (by omega)

theorem forward {k b : Nat} {t : Tails} {es : List Edge} {a u : Nat → Bool}
    (inside : Scoped k es) (old : Old k b t)
    (agree : ExactOn k a u t) (indep : Independent a es) :
    ∃ w : Nat → Bool, (∀ v < b, w v = u v) ∧ (route b t es).eval w = true := by
  induction es generalizing b t u with
  | nil => exact ⟨u,fun _ _ => rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨l,r,apart⟩ := inside e List.mem_cons_self
    let ext : Nat → Bool := Function.update (Function.update u b (a e.1)) (b+1) (a e.2)
    have same (v : Nat) (hv : v < b) : ext v = u v := by
      simp [ext,Function.update_of_ne (Nat.ne_of_lt hv),Function.update_of_ne (show v ≠ b+1 by omega)]
    have lval : ext b = a e.1 := by
      simp [ext,Function.update_of_ne (show b ≠ b+1 by omega)]
    have rval : ext (b+1) = a e.2 := by simp [ext]
    have step : (stepRows b t e).eval ext = true := by
      apply (step_exact b t e ext).mpr
      rw [same _ (old _ l),same _ (old _ r),agree _ l,agree _ r,lval,rval]
      exact ⟨id,id,indep e List.mem_cons_self⟩
    have agrees : ExactOn k a ext (next b t e) := by
      intro v hv
      by_cases hl : v = e.1
      · subst v
        rw [next_left apart,lval]
      · by_cases hr : v = e.2
        · subst v
          rw [next_right,rval]
        · rw [next_other hl hr,same _ (old _ hv),agree _ hv]
    obtain ⟨w,hold,tailHit⟩ := ih (fun q h => inside q (List.mem_cons_of_mem _ h))
      (next_old old apart) agrees (fun q h => indep q (List.mem_cons_of_mem _ h))
    refine ⟨w,fun v hv => (hold v (by omega)).trans (same v hv),?_⟩
    rw [route,CNF.eval_append,Bool.and_eq_true]
    exact ⟨(preserve_step old ⟨l,r⟩ hold).trans step,tailHit⟩

theorem backward {k b : Nat} {t : Tails} {es : List Edge} {a w : Nat → Bool}
    (inside : Scoped k es) (carries : Carries k a w t) (model : (route b t es).eval w = true) :
    Independent a es := by
  induction es generalizing b t with
  | nil => intro e h; contradiction
  | cons e es ih =>
    rw [route,CNF.eval_append,Bool.and_eq_true] at model
    obtain ⟨l,r,apart⟩ := inside e List.mem_cons_self
    obtain ⟨goL,goR,noBoth⟩ := (step_exact b t e w).mp model.1
    have carriesNext : Carries k a w (next b t e) := by
      intro v hv on
      by_cases hl : v = e.1
      · subst v
        rw [next_left apart]
        exact goL (carries _ l on)
      · by_cases hr : v = e.2
        · subst v
          rw [next_right]
          exact goR (carries _ r on)
        · rw [next_other hl hr]
          exact carries v hv on
    intro c used yes
    rcases List.mem_cons.mp used with rfl | later
    · apply Bool.eq_false_iff.mpr
      intro bOn
      exact Bool.false_ne_true ((noBoth (goL (carries _ l yes))).symm.trans (goR (carries _ r bOn)))
    · exact ih (fun v hv => inside v (List.mem_cons_of_mem _ hv)) carriesNext model.2 c later yes

end CanonicalResidual.Coverage.ConflictFanout

#print axioms CanonicalResidual.Coverage.ConflictFanout.forward
#print axioms CanonicalResidual.Coverage.ConflictFanout.backward

