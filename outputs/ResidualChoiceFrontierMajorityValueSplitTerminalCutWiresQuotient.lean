import ResidualChoiceFrontierMajorityValueSplitTerminalCutWires

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Wires

open SignedSharing (Form Triple Source rowHolds)
open Ports.Closure (cleaned cleanStep quotient coalesce)

def first (f : Form) : Option (Triple × Triple) :=
  (f.find? fun r => (f.find? (wire r)).isSome).bind fun r =>
    (f.find? (wire r)).map fun s => (r,s)

theorem first_hit {f : Form} {r s : Triple} (res : first f = some (r,s)) :
    r ∈ f ∧ s ∈ f ∧ wire r s = true := by
  cases h : f.find? (fun r => (f.find? (wire r)).isSome) with
  | none => simp [first,h] at res
  | some x =>
    cases h' : f.find? (wire x) with
    | none => simp [first,h,h'] at res
    | some y =>
      have eq : (x,y) = (r,s) := by simpa [first,h,h'] using res
      cases eq
      exact ⟨List.mem_of_find?_eq_some h,List.mem_of_find?_eq_some h',List.find?_some h'⟩

theorem first_none {f : Form} : first f = none ↔ wires f = [] := by
  have noPair : first f = none ↔ ∀ r ∈ f,∀ s ∈ f,wire r s = false := by
    cases h : f.find? (fun r => (f.find? (wire r)).isSome) with
    | none =>
      refine ⟨fun _ r hr s hs => ?_,fun _ => by simp [first,h]⟩
      have outer := List.find?_eq_none.mp h r hr
      have inner : f.find? (wire r) = none := by simpa using outer
      exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp inner s hs)
    | some r =>
      have outer := List.find?_some h
      cases h' : f.find? (wire r) with
      | none => simp [h'] at outer
      | some s =>
        constructor
        · simp [first,h,h']
        · intro no
          have yes := List.find?_some h'
          rw [no r (List.mem_of_find?_eq_some h) s (List.mem_of_find?_eq_some h')] at yes
          contradiction
  rw [noPair]
  constructor
  · intro no
    by_contra nonempty
    obtain ⟨e,me⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨r,hr,s,hs,yes,_⟩ := wires_exact.mp me
    rw [no r hr s hs] at yes
    contradiction
  · intro empty r hr s hs
    cases yes : wire r s
    · rfl
    · have mem := wire_member hr hs yes
      rw [empty] at mem
      exact (List.not_mem_nil mem).elim

def mergePair (q : Query) (p : Triple × Triple) : Query :=
  let x := quotient q (p.1.1,p.2.1)
  (cleaned x.1,x.2)

theorem mergePair_pinned {q : Query} {r s : Triple} (hr : r ∈ q.1) (hs : s ∈ q.1)
    (hit : wire r s = true) : Pinned (mergePair q (r,s)) ↔ Pinned q := by
  change Pinned (cleaned (quotient q (r.1,s.1)).1,(quotient q (r.1,s.1)).2) ↔ Pinned q
  rw [Ports.Closure.cleaned_pinned,Ports.Closure.quotient_exact]
  constructor
  · rintro ⟨b,valid,yes,no,_⟩
    exact ⟨b,valid,yes,no⟩
  · rintro ⟨b,valid,yes,no⟩
    exact ⟨b,valid,yes,no,wire_sound hit (valid r hr) (valid s hs)⟩

theorem mergePair_shrinks {q : Query} {r s : Triple} (hr : r ∈ q.1)
    (hit : wire r s = true) : (mergePair q (r,s)).1.length < q.1.length := by
  let ρ := coalesce (r.1,s.1)
  have same : ρ r.1 = ρ s.1 := Ports.Closure.coalesce_ports _
  obtain ⟨_,w,l,_⟩ := (wire_exact ..).mp hit
  have gone : Ports.Closure.tautology (Pivot.rename ρ r) = true := by
    rcases (tailOf_exact ..).mp l with ⟨meet,_⟩ | ⟨meet,_⟩
    · simp [Ports.Closure.tautology,Pivot.rename,meet,same]
    · simp [Ports.Closure.tautology,Pivot.rename,meet,same]
  change (cleaned (q.1.map (Pivot.rename ρ))).length < q.1.length
  have short : (cleaned (q.1.map (Pivot.rename ρ))).length < (q.1.map (Pivot.rename ρ)).length :=
    List.length_filter_lt_length_iff_exists.mpr
      ⟨Pivot.rename ρ r,List.mem_map_of_mem hr,by simp [gone]⟩
  simpa only [List.length_map] using short

def select (q : Query) : Option Query := (cleanStep q).or ((first q.1).map (mergePair q))

theorem select_cases {q out : Query} (hit : select q = some out) :
    cleanStep q = some out ∨ ∃ r s,first q.1 = some (r,s) ∧ out = mergePair q (r,s) := by
  cases h : cleanStep q with
  | some x => exact .inl (by simpa [select,h] using hit)
  | none =>
    cases h' : first q.1 with
    | none => simp [select,h,h'] at hit
    | some p =>
      obtain ⟨r,s⟩ := p
      exact .inr ⟨r,s,rfl,by simpa [select,h,h'] using hit.symm⟩

theorem select_pinned {q out : Query} (hit : select q = some out) :
    Pinned out ↔ Pinned q := by
  rcases select_cases hit with h | ⟨r,s,h,rfl⟩
  · exact Ports.Closure.cleanStep_pinned h
  · obtain ⟨hr,hs,wire⟩ := first_hit h
    exact mergePair_pinned hr hs wire

theorem select_shrinks {q out : Query} (hit : select q = some out) :
    out.1.length < q.1.length := by
  rcases select_cases hit with h | ⟨r,s,h,rfl⟩
  · exact Ports.Closure.cleanStep_shrinks h
  · obtain ⟨hr,_,wire⟩ := first_hit h
    exact mergePair_shrinks hr wire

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
  have stopped (n : Nat) (q : Query) (bound : q.1.length ≤ n) : select (step^[n] q) = none := by
    induction n generalizing q with
    | zero =>
      change select q = none
      cases h : select q with
      | none => rfl
      | some out => have short := select_shrinks h; omega
    | succ n ih =>
      cases h : select q with
      | none =>
        have fixed : step q = q := by simp [step,h]
        rwa [Function.iterate_fixed fixed]
      | some out =>
        rw [Function.iterate_succ_apply]
        apply ih
        have short := select_shrinks h
        rw [step,h,Option.getD_some]
        omega
  exact stopped _ _ le_rfl

theorem core_has_no_wire (q : Query) : wires (core q).1 = [] := by
  have stop := core_fixed q
  apply first_none.mp
  cases h : cleanStep (core q) <;> cases h' : first (core q).1 <;> simp [select,h,h'] at stop ⊢

def decide (q : Query) : Option Bool := Anchors.decide (core q)

theorem decide_sound {q : Query} {b : Bool} (answer : decide q = some b) :
    b = true ↔ Pinned q :=
  (Anchors.decide_sound answer).trans (core_pinned q)

def solve (q : Query) : Option Bool := (decide q).or (Anchors.solve q)

theorem solve_sound {q : Query} {b : Bool} (answer : solve q = some b) :
    b = true ↔ Pinned q := by
  cases h : decide q with
  | none => exact Anchors.solve_sound (by simpa [solve,h] using answer)
  | some x => exact decide_sound (by simpa [solve,h] using answer)

theorem solve_retains {q : Query} {b : Bool} (known : Anchors.solve q = some b) : solve q = some b := by
  cases h : decide q with
  | none => simpa [solve,h] using known
  | some x =>
    have eq := Bool.eq_iff_iff.mpr ((decide_sound h).trans (Anchors.solve_sound known).symm)
    simp [solve,h,eq]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Wires
