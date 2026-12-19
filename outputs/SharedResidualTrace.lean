import SharedResidualSearch

/-! A completed rejection visits every key reachable from the root. -/
namespace SharedResidualSearch

open AmortizedBitSearch

variable {Q : Type} [DecidableEq Q]

inductive Reached (reduce : Q → Action Q) (root : Q) : Q → Prop where
  | initial : Reached reduce root root
  | child {q children next} : Reached reduce root q → reduce q = .branch children →
      next ∈ children → Reached reduce root next

omit [DecidableEq Q] in
private theorem checked_mono {reduce : Q → Action Q} {old new : List Q} {q : Q}
    (check : Checked reduce old q) (sub : old ⊆ new) : Checked reduce new q := by
  rcases check with no | ⟨children, step, covered⟩
  · exact Or.inl no
  · exact Or.inr ⟨children, step, fun _ member => sub (covered member)⟩

theorem rejected_trace_closed (reduce : Q → Action Q) (fuel : Nat) (done pending : List Q)
    (no : explore reduce fuel done pending = some false) :
    let trace := callTrace reduce fuel done pending
    pending ⊆ done ++ trace ∧ ∀ q ∈ trace, Checked reduce (done ++ trace) q := by
  induction fuel generalizing done pending with
  | zero =>
    cases pending with
    | nil => simp [callTrace, runLogged]
    | cons q todo => simp [explore, runLogged] at no
  | succ fuel ih =>
    cases pending with
    | nil => simp [callTrace, runLogged]
    | cons q todo =>
      have assemble (next : List Q) (ran : explore reduce fuel (q :: done) next = some false)
          (enters : q :: todo ⊆ (q :: done) ++ next)
          (head : Checked reduce ((q :: done) ++ next) q) :
          let tail := callTrace reduce fuel (q :: done) next
          q :: todo ⊆ done ++ q :: tail ∧ ∀ x ∈ q :: tail, Checked reduce (done ++ q :: tail) x := by
        let tail := callTrace reduce fuel (q :: done) next
        obtain ⟨visits, checked⟩ := ih (q :: done) next ran
        have moved : (q :: done) ++ tail ⊆ done ++ q :: tail := by
          intro x hx
          simpa only [List.mem_append, List.mem_cons, or_assoc, or_left_comm, or_comm] using hx
        have reaches : (q :: done) ++ next ⊆ done ++ q :: tail := by
          intro x hx
          rcases List.mem_append.mp hx with old | awaiting
          · exact moved (List.mem_append_left _ old)
          · exact moved (visits awaiting)
        refine ⟨fun _ hx => reaches (enters hx), ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | later
        · exact checked_mono head reaches
        · exact checked_mono (checked x later) moved
      cases step : reduce q with
      | answer answer =>
        cases answer with
        | true => simp [explore, runLogged, step] at no
        | false =>
          have ran : explore reduce fuel (q :: done) todo = some false := by
            simpa only [explore, runLogged, step] using no
          have enters : q :: todo ⊆ (q :: done) ++ todo := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | later
            · simp
            · exact List.mem_append_right _ later
          simpa only [callTrace, runLogged, step] using assemble todo ran enters (Or.inl step)
      | branch children =>
        let next := discover (q :: done) todo children
        have ran : explore reduce fuel (q :: done) next = some false := by
          simpa only [explore, runLogged, step, next] using no
        have enters : q :: todo ⊆ (q :: done) ++ next := by
          intro x hx
          have old : x ∈ (q :: done) ++ todo := by
            rcases List.mem_cons.mp hx with rfl | later
            · simp
            · exact List.mem_append_right _ later
          exact (memDiscover _ _ _ _).mpr (Or.inl old)
        have checked : Checked reduce ((q :: done) ++ next) q :=
          Or.inr ⟨children, step, fun _ h => (memDiscover _ _ _ _).mpr (Or.inr h)⟩
        simpa only [callTrace, runLogged, step, next] using assemble next ran enters checked

theorem reached_mem_rejected {reduce : Q → Action Q} {fuel : Nat} {root q : Q}
    (rejected : explore reduce fuel [] [root] = some false) (path : Reached reduce root q) :
    q ∈ callTrace reduce fuel [] [root] := by
  obtain ⟨starts, checked⟩ := rejected_trace_closed reduce fuel [] [root] rejected
  simp only [List.nil_append] at starts checked
  induction path with
  | initial => exact starts (by simp)
  | child _ step used ih =>
    rcases checked _ ih with no | ⟨children, found, covered⟩
    · simp [step] at no
    · rw [step] at found
      cases found
      exact covered used

end SharedResidualSearch

#print axioms SharedResidualSearch.reached_mem_rejected
