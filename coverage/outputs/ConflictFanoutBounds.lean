
import ConflictFanout

namespace CanonicalResidual.Coverage.ConflictFanout

open Cslib.Logic.PL

def Live (k : Nat) (t : Tails) (v : Nat) : Prop := ∃ u < k, t u = v
def Separate (k : Nat) (t : Tails) : Prop := ∀ u < k, ∀ v < k, t u = t v → u = v

private theorem next_value (b : Nat) (t : Tails) (e : Edge) (v : Nat) :
    next b t e v = if v = e.2 then b+1 else if v = e.1 then b else t v := by
  simp [next,Function.update_apply]

theorem next_separate {k b : Nat} {t : Tails} {e : Edge}
    (old : Old k b t) (separate : Separate k t) (apart : e.1 ≠ e.2) : Separate k (next b t e) := by
  intro u hu v hv same
  have lu := old u hu
  have lv := old v hv
  rw [next_value,next_value] at same
  by_cases uR : u = e.2 <;> by_cases vR : v = e.2 <;>
    by_cases uL : u = e.1 <;> by_cases vL : v = e.1 <;>
    simp only [uR,vR,uL,vL,apart,Ne.symm apart,ite_true,ite_false] at same
  all_goals first | omega | exact separate u hu v hv same

private theorem live_back {k b : Nat} {t : Tails} {e : Edge} {v : Nat}
    (lt : v < b) (apart : e.1 ≠ e.2) (h : Live k (next b t e) v) : Live k t v := by
  obtain ⟨u,hu,eq⟩ := h
  rw [next_value] at eq
  by_cases uR : u = e.2 <;> by_cases uL : u = e.1 <;>
    simp only [uR,uL,apart,Ne.symm apart,ite_true,ite_false] at eq
  all_goals first | (exfalso; omega) | exact ⟨u,hu,eq⟩

private theorem spent {k b : Nat} {t : Tails} {e : Edge} {v : Nat}
    (l : e.1 < k) (r : e.2 < k) (sep : Separate k t) (apart : e.1 ≠ e.2) (oldv : v < b)
    (uses : v = t e.1 ∨ v = t e.2) : ¬ Live k (next b t e) v := by
  rintro ⟨u,hu,eq⟩
  rw [next_value] at eq
  by_cases ur : u = e.2
  · simp [ur] at eq
    omega
  by_cases ul : u = e.1
  · simp [ur,ul,apart] at eq
    omega
  simp [ur,ul,apart] at eq
  rcases uses with h | h
  · exact ul (sep u hu e.1 l (eq.trans h))
  · exact ur (sep u hu e.2 r (eq.trans h))

private theorem count_step (b : Nat) (t : Tails) (e : Edge) (v : Nat) :
    (stepRows b t e).vars.count v =
      (if v = t e.1 then 1 else 0) + (if v = t e.2 then 1 else 0) +
        2 * (if v = b then 1 else 0) + 2 * (if v = b+1 then 1 else 0) := by
  change [t e.1,b,t e.2,b+1,b,b+1].count v = _
  have same (x : Nat) : (if x == v then (1 : Nat) else 0) = if v = x then 1 else 0 := by
    by_cases h : v = x
    · simp [h]
    · simp [h,Ne.symm h]
  simp only [List.count_cons,List.count_nil,same]
  omega

/-- Each old variable is consumed as a tail at most once. A fresh variable
has its incoming wire and edge clause, and can later be a tail at most once. -/
theorem occurrence {k b : Nat} {t : Tails} {es : List Edge}
    (inside : Scoped k es) (old : Old k b t) (sep : Separate k t) :
    (∀ v, (route b t es).vars.count v ≤ 3) ∧
    (∀ v < b, (route b t es).vars.count v ≤ 1) ∧
    (∀ v < b, ¬ Live k t v → (route b t es).vars.count v = 0) := by
  induction es generalizing b t with
  | nil => simp [route,CNF.vars]
  | cons e es ih =>
    obtain ⟨l,r,apart⟩ := inside e List.mem_cons_self
    have left := old e.1 l
    have right := old e.2 r
    have distinct : t e.1 ≠ t e.2 := fun h => apart (sep e.1 l e.2 r h)
    obtain ⟨top,oldTail,unused⟩ := ih
      (fun x hx => inside x (List.mem_cons_of_mem _ hx)) (next_old old apart) (next_separate old sep apart)
    have total (v : Nat) :
        (route b t (e::es)).vars.count v =
          (stepRows b t e).vars.count v + (route (b+2) (next b t e) es).vars.count v := by
      rw [route,CNF.vars_append,List.count_append]
    have oldLocal (v : Nat) (h : v < b) : (stepRows b t e).vars.count v ≤ 1 := by
      rw [count_step]
      simp only [show v ≠ b by omega,show v ≠ b+1 by omega,ite_false]
      by_cases a : v = t e.1
      · by_cases d : v = t e.2
        · exact (distinct (a.symm.trans d)).elim
        · simp only [a,d,distinct,Ne.symm distinct,ite_true,ite_false]
          decide
      · by_cases d : v = t e.2 <;> simp only [a,d,distinct,Ne.symm distinct,ite_true,ite_false] <;> decide
    have zeroLocal (v : Nat) (h : v < b) (off : v ≠ t e.1 ∧ v ≠ t e.2) :
        (stepRows b t e).vars.count v = 0 := by
      simp [count_step,off.1,off.2,show v ≠ b by omega,show v ≠ b+1 by omega]
    have maxOld (v : Nat) (h : v < b) : (route b t (e::es)).vars.count v ≤ 1 := by
      rw [total]
      by_cases uses : v = t e.1 ∨ v = t e.2
      · rw [unused v (by omega) (spent l r sep apart h uses)]
        simpa using oldLocal v h
      · have off : v ≠ t e.1 ∧ v ≠ t e.2 := ⟨fun e => uses (.inl e),fun e => uses (.inr e)⟩
        rw [zeroLocal v h off]
        simpa using oldTail v (by omega)
    refine ⟨?_,maxOld,?_⟩
    · intro v
      by_cases h : v < b
      · exact (maxOld v h).trans (by decide)
      · rw [total,count_step]
        simp only [show v ≠ t e.1 by omega,show v ≠ t e.2 by omega,ite_false]
        by_cases newer : v < b+2
        · by_cases vb : v = b
          · subst v
            have limit := oldTail b (by omega)
            simp only [ite_true,show b ≠ b+1 by omega,ite_false]
            omega
          · have vb1 : v = b+1 := by omega
            subst v
            have limit := oldTail (b+1) (by omega)
            simp only [ite_true,show b+1 ≠ b by omega,ite_false]
            omega
        · have limit := top v
          simp only [show v ≠ b by omega,show v ≠ b+1 by omega,ite_false]
          omega
    · intro v h off
      rw [total,zeroLocal v h ⟨fun eq => off ⟨e.1,l,eq.symm⟩,fun eq => off ⟨e.2,r,eq.symm⟩⟩]
      simp only [Nat.zero_add]
      exact unused v (by omega) (fun hLive => off (live_back h apart hLive))

end CanonicalResidual.Coverage.ConflictFanout

#print axioms CanonicalResidual.Coverage.ConflictFanout.occurrence




