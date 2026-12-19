import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEquality

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality

open SignedSharing (Triple)
open Ports.Closure (cleanStep quotient coalesce)

private theorem no_cleanup {q : Query} {r : Triple} (stop : cleanStep q = none) (listed : r ∈ q.1) :
    Ports.Closure.tautology r = false ∧ Ports.Closure.equalityRow r = false := by
  let f := Ports.Closure.cleaned q.1
  have found : f.find? Ports.Closure.equalityRow = none := by
    cases pick : f.find? Ports.Closure.equalityRow with
    | none => rfl
    | some t => simp [cleanStep,← show f = Ports.Closure.cleaned q.1 from rfl,pick] at stop
  have noShort : ¬ f.length < q.1.length := by
    intro shorter
    simp [cleanStep,← show f = Ports.Closure.cleaned q.1 from rfl,found,shorter] at stop
  have same : f = q.1 := (Ports.Closure.cleaned_sublist _).eq_of_length_le (Nat.le_of_not_gt noShort)
  have survived : r ∈ f := same ▸ listed
  constructor
  · simpa only [Bool.not_eq_true'] using (List.mem_filter.mp survived).2
  · exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp found r survived)

theorem cleanup_exists_of_rename {q : Query} {ρ : Nat → Nat} {p x : Nat} (apart : p ≠ x)
    (same : ρ p = ρ x)
    (cooccur : ∃ r ∈ q.1,p ∈ Pivot.rowNames r ∧ x ∈ Pivot.rowNames r) :
    ∃ out,cleanStep (q.1.map (Pivot.rename ρ),ρ q.2.1,ρ q.2.2) = some out := by
  by_contra! noResult
  let renamed : Query := (q.1.map (Pivot.rename ρ),ρ q.2.1,ρ q.2.2)
  have missing : cleanStep renamed = none := by
    cases h : cleanStep renamed with
    | none => rfl
    | some out => exact (noResult out h).elim
  obtain ⟨r,used,atP,atX⟩ := cooccur
  have used' : Pivot.rename ρ r ∈ renamed.1 := List.mem_map_of_mem used
  obtain ⟨a,b⟩ := no_cleanup missing used'
  have first : ρ r.1 ≠ ρ r.2.1 := fun h => (Bool.eq_false_iff.mp a)
    (by simp [Ports.Closure.tautology,Pivot.rename,h])
  have second : ρ r.1 ≠ ρ r.2.2 := fun h => (Bool.eq_false_iff.mp a)
    (by simp [Ports.Closure.tautology,Pivot.rename,h])
  have ends : ρ r.2.1 ≠ ρ r.2.2 := fun h => (Bool.eq_false_iff.mp b)
    (by simp [Ports.Closure.equalityRow,Pivot.rename,h])
  simp only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at atP atX
  rcases atP with h | h | h <;> rcases atX with k | k | k <;> grind

theorem quotient_cleanup_exists {q : Query} {p x : Nat} (apart : p ≠ x)
    (cooccur : ∃ r ∈ q.1,p ∈ Pivot.rowNames r ∧ x ∈ Pivot.rowNames r) :
    ∃ out,cleanStep (quotient q (p,x)) = some out :=
  cleanup_exists_of_rename apart (Ports.Closure.coalesce_ports (p,x)) cooccur

theorem quotient_recognized {q : Query} {p x : Nat} (safe : recognizes q.1 p x = true) :
    Pinned (quotient q (p,x)) ↔ Pinned q := by
  rw [Ports.Closure.quotient_exact]
  constructor
  · rintro ⟨a,model,yes,no,_⟩
    exact ⟨a,model,yes,no⟩
  · rintro ⟨a,model,yes,no⟩
    exact ⟨a,model,yes,no,recognizes_source safe model⟩

def select (q : Query) : Option Query :=
  (cleanStep q).or ((first q.1).bind fun p => cleanStep (quotient q p))

theorem select_cases {q out : Query} (success : select q = some out) :
    cleanStep q = some out ∨ ∃ p x,first q.1 = some (p,x) ∧ cleanStep (quotient q (p,x)) = some out := by
  cases early : cleanStep q with
  | some t => exact Or.inl (by simpa [select,early] using success)
  | none =>
    cases next : first q.1 with
    | none => simp [select,early,next] at success
    | some pair =>
      obtain ⟨p,x⟩ := pair
      exact Or.inr ⟨p,x,rfl,by simpa [select,early,next] using success⟩

theorem select_none (q : Query) : select q = none ↔ cleanStep q = none ∧ first q.1 = none := by
  cases early : cleanStep q with
  | some out => simp [select,early]
  | none =>
    cases next : first q.1 with
    | none => simp [select,early,next]
    | some pair =>
      obtain ⟨p,x⟩ := pair
      obtain ⟨_,found,different,_⟩ := first_hit next
      obtain ⟨out,clean⟩ := quotient_cleanup_exists (q := q) different (target_in_row found)
      simp [select,early,next,clean]

theorem select_pinned {q out : Query} (success : select q = some out) : Pinned out ↔ Pinned q := by
  rcases select_cases success with early | ⟨p,x,hit,clean⟩
  · exact Ports.Closure.cleanStep_pinned early
  · exact (Ports.Closure.cleanStep_pinned clean).trans (quotient_recognized (first_hit hit).2.2.2)

theorem select_shrinks {q out : Query} (success : select q = some out) :
    out.1.length < q.1.length := by
  rcases select_cases success with early | ⟨p,x,_,clean⟩
  · exact Ports.Closure.cleanStep_shrinks early
  · have smaller := Ports.Closure.cleanStep_shrinks clean
    simpa only [quotient,List.length_map] using smaller

def step (q : Query) : Query := (select q).getD q

def core (q : Query) : Query := step^[q.1.length] q

theorem step_pinned (q : Query) : Pinned (step q) ↔ Pinned q := by
  cases h : select q with
  | none => simp [step,h]
  | some out => simpa only [step,h,Option.getD_some] using select_pinned h

theorem core_pinned (q : Query) : Pinned (core q) ↔ Pinned q := by
  have preserve (n : Nat) : Pinned (step^[n] q) ↔ Pinned q := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_pinned,ih]
  exact preserve _

theorem core_fixed (q : Query) : select (core q) = none := by
  have stopped (n : Nat) (q : Query) (budget : q.1.length ≤ n) : select (step^[n] q) = none := by
    induction n generalizing q with
    | zero =>
      change select q = none
      cases s : select q with
      | none => rfl
      | some out => have small := select_shrinks s; omega
    | succ n ih =>
      cases s : select q with
      | none =>
        have fix : step q = q := by simp [step,s]
        rwa [Function.iterate_fixed fix]
      | some out =>
        rw [Function.iterate_succ_apply]
        apply ih
        have small := select_shrinks s
        rw [step,s,Option.getD_some]
        omega
  exact stopped _ _ le_rfl

theorem core_no_candidate (q : Query) : first (core q).1 = none :=
  ((select_none _).mp (core_fixed q)).2

def solve (q : Query) : Option Bool := (Wires.solve (core q)).or (Wires.solve q)

theorem solve_sound {q : Query} {b : Bool} (answer : solve q = some b) :
    b = true ↔ Pinned q := by
  cases h : Wires.solve (core q) with
  | none => exact Wires.solve_sound (by simpa [solve,h] using answer)
  | some c =>
    have after : Wires.solve (core q) = some b := by simpa [solve,h] using answer
    exact (Wires.solve_sound after).trans (core_pinned q)

theorem solve_retains {q : Query} {b : Bool} (known : Wires.solve q = some b) :
    solve q = some b := by
  cases h : Wires.solve (core q) with
  | none => simpa [solve,h] using known
  | some c =>
    have eq := Bool.eq_iff_iff.mpr ((Wires.solve_sound h).trans ((core_pinned q).trans (Wires.solve_sound known).symm))
    simp [solve,h,eq]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality
