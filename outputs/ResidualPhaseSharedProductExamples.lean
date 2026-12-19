import ResidualPhaseSharedProductDecision

namespace CanonicalResidual.ProjectionWidth.SharedProduct

open Cslib.Logic.PL
open Unate (Phases)

set_option maxHeartbeats 400000

private def left : Clause Nat := [(0,true),(1,true)]
private def right : Clause Nat := [(2,true),(3,true)]
private def wide : Clause Nat := [(0,true),(1,true),(2,true),(3,true)]
private def positive : Clause Nat := [(0,true),(2,true)]
private def negative : Clause Nat := [(0,false),(2,false)]

private def fixture (c : Clause Nat) : Phases := ([c,left],[c,right])

private theorem check_one {c r : Clause Nat} (shape : c.length ≤ 2) :
    ∃ b, decidePrepared ([c],[],[r]) = some b ∧
      (b = true ↔ ∀ a, c.eval a = true → r.eval a = true) := by
  let q : Check := (([c],[]),r)
  have binaryContext : ∀ s ∈ q.1.1, s.length ≤ 2 := by
    intro s hs
    cases List.mem_singleton.mp hs
    exact shape
  have binaryQuery : binary (query q) = true := by
    apply (binary_spec _).mpr
    change ∀ s ∈ pinned q ++ refineRows (pinned q) [], s.length ≤ 2
    simpa [refineRows] using pinned_binary (q := q) binaryContext
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp (probe_total (q := q) (.inr binaryQuery))
  have decided : decidePrepared ([c],[],[r]) = some b := by
    unfold decidePrepared
    change decideResults [probe q] = _
    rw [hit]
    cases b <;> rfl
  refine ⟨b,decided,?_⟩
  simpa [q] using probe_exact binaryContext hit

private theorem avoided_by_positive :
    decidePrepared (prepare (fixture positive)) = some true := by
  have prepared : prepare (fixture positive) = ([positive],[],[wide]) := by decide +kernel
  obtain ⟨b,hb,correct⟩ := check_one (c := positive) (r := wide) (by decide +kernel)
  have yes : b = true := correct.mpr (fun a hc => by
    obtain ⟨l,hl,holds⟩ := (Clause.eval_eq_true_iff ..).mp hc
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,
      (show positive ⊆ wide from by simp [positive,wide]) hl,holds⟩)
  rwa [prepared,← yes]

private theorem realized_with_negative :
    decidePrepared (prepare (fixture negative)) = some false := by
  have prepared : prepare (fixture negative) = ([negative],[],[wide]) := by decide +kernel
  obtain ⟨b,hb,correct⟩ := check_one (c := negative) (r := wide) (by decide +kernel)
  have no : b = false := Bool.eq_false_iff.mpr fun yes =>
    Bool.false_ne_true (show wide.eval (fun _ => false) = true from (correct.mp yes) _ (by decide +kernel))
  rwa [prepared,← no]

theorem shared_context_changes_answer :
    separate (fixture positive) = separate (fixture negative) ∧
    (products (separate (fixture positive))).length = 1 ∧
    decidePrepared (prepare (fixture positive)) = some true ∧
    decidePrepared (prepare (fixture negative)) = some false := by
  exact ⟨by decide +kernel,by decide +kernel,avoided_by_positive,realized_with_negative⟩

private theorem cover_without_wide {p : Phases}
    (each : ∀ x ∈ ([0,1,2,3] : List Nat), Unate.model p (· == x))
    (rejected : ¬ Unate.model p (fun _ => false)) : ¬ Unate.WidthThree p := by
  rw [Unate.WidthThree,representable_iff]
  intro full
  apply rejected
  apply full
  intro xs small _
  obtain ⟨x,live,away⟩ : ∃ x ∈ ([0,1,2,3] : List Nat), x ∉ xs := by
    by_contra! all
    have four := (show ([0,1,2,3] : List Nat).Nodup by decide).length_le_of_subset all
    simp at four
    omega
  exact ⟨(· == x),each x live,fun v hv => by
    have ne : v ≠ x := fun eq => away (eq ▸ hv)
    simp [ne]⟩

theorem shared_context_changes_representability :
    Unate.WidthThree (fixture positive) ∧ ¬ Unate.WidthThree (fixture negative) ∧
      ¬ Unate.WidthThree (separate (fixture positive)) := by
  have relevant {p : Phases}
      (four : p.1.eval (· == 0) = true ∨ p.2.eval (· == 0) = true)
      (one : p.1.eval (· == 1) = true ∨ p.2.eval (· == 1) = true)
      (two : p.1.eval (· == 2) = true ∨ p.2.eval (· == 2) = true)
      (three : p.1.eval (· == 3) = true ∨ p.2.eval (· == 3) = true)
      (no : ¬ Unate.model p (fun _ => false)) : ¬ Unate.WidthThree p := by
    apply cover_without_wide (p := p) _ no
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact four
    · exact one
    · exact two
    · exact three
  refine ⟨?_,relevant (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold Unate.model; decide +kernel),
    relevant (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by unfold Unate.model; decide +kernel)⟩
  refine ⟨[positive],?_,?_,?_⟩
  · intro r hr
    cases List.mem_singleton.mp hr
    decide +kernel
  · intro v hv
    obtain ⟨r,hr,b,h⟩ := CNF.mem_vars.mp hv
    cases List.mem_singleton.mp hr
    exact List.mem_append_left _ (CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨positive,List.mem_cons_self,b,h⟩))
  · intro a
    cases h0 : a 0 <;> cases h2 : a 2 <;>
      simp [Unate.model,fixture,positive,left,right,CNF.eval_cons,Clause.eval_cons,Literal.eval,h0,h2]

private def implications : CNF Nat := [[(0,false),(1,true)]]
private def triple : Clause Nat := [(0,true),(1,true),(2,true)]

theorem semantic_deletion_without_pins :
    shorten implications triple = [[(1,true),(2,true)]] := by
  have small : ∀ s ∈ implications, s.length ≤ 2 := by
    intro s hs
    cases List.mem_singleton.mp hs
    decide +kernel
  have no : JointPivot.implies (implications,[triple]) = false :=
    Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true
      (show CNF.eval (fun _ => false) [triple] = true from (JointPivot.implies_spec _ _ small).mp h _ (by decide +kernel)))
  have cutAtZero : cut implications triple (0,true) = true := by
    apply (JointPivot.implies_spec _ _ ?_).mpr
    · intro a h
      cases h0 : a 0 <;> cases h1 : a 1 <;>
        simp [implications,triple,removeLiteral,CNF.eval_cons,Clause.eval_cons,Literal.eval,h0,h1] at *
    · intro s hs
      rcases List.mem_append.mp hs with hc | pin
      · exact small s hc
      · cases List.mem_singleton.mp pin
        decide +kernel
  have first : triple.find? (cut implications triple) = some (0,true) := by
    change ((0,true) :: [(1,true),(2,true)]).find? (cut implications triple) = _
    rw [List.find?_cons,cutAtZero]
  rw [shorten,ite_eq_right (by simp only [no,Bool.false_eq_true,not_false_eq_true]),first]
  rfl

private def remote : Clause Nat := [(5,true),(4,true),(6,true)]
private def splitFixture : Phases := ([left,[(4,true),(5,true)]],[right,[(4,true),(6,true)]])

private theorem refute_implication {f g : CNF Nat} (shape : ∀ r ∈ f, r.length ≤ 2)
    (a : Nat → Bool) (yes : f.eval a = true) (no : g.eval a = false) :
    JointPivot.implies (f,g) = false :=
  Bool.eq_false_iff.mpr (fun h => Bool.false_ne_true
    (no.symm.trans ((JointPivot.implies_spec f g shape).mp h a yes)))

theorem independent_ternary_can_leave_a_probe_unknown :
    wide ∈ (prepare splitFixture).2.2 ∧
      probe (((prepare splitFixture).1,(prepare splitFixture).2.1),wide) = none := by
  let d := prepare splitFixture
  let q : Check := (([],[remote]),wide)
  have shape : ∀ r ∈ pinned q, r.length ≤ 2 :=
    pinned_binary (q := q) (by simp [q])
  have contextNo : JointPivot.implies ([],[wide]) = false :=
    refute_implication (by simp) (fun _ => false) (by decide +kernel) (by decide +kernel)
  have wholeNo : JointPivot.implies (pinned q,[remote]) = false :=
    refute_implication shape (fun _ => false) (by decide +kernel) (by decide +kernel)
  have cantCut (l : Literal Nat) (used : l ∈ remote) : cut (pinned q) remote l = false := by
    have small : ∀ r ∈ pinned q ++ [[l]], r.length ≤ 2 := by
      intro r hr
      rcases List.mem_append.mp hr with prior | pin
      · exact shape r prior
      · cases List.mem_singleton.mp pin
        exact (show (1 : Nat) ≤ 2 by decide)
    apply refute_implication small (· == l.1)
    all_goals
      simp only [remote,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl | rfl <;> decide +kernel
  have findNone : remote.find? (cut (pinned q) remote) = none :=
    List.find?_eq_none.mpr (fun l hl => by simp [cantCut l hl])
  have kept : shorten (pinned q) remote = [remote] := by
    rw [shorten,ite_eq_right (by simp [wholeNo]),findNone]
    rfl
  have stillWide : ¬ binary (query q) = true := by
    intro h
    have live : remote ∈ query q := by
      change remote ∈ pinned q ++ refineRows (pinned q) [remote]
      simp [refineRows,kept]
    have raw := (binary_spec _).mp h remote live
    exact (show ¬ remote.length ≤ 2 by decide) raw
  have answer : probe q = none := by
    change (if JointPivot.implies ([],[wide]) then some true else decideBinary (query q)) = _
    rw [ite_eq_right (by simp [contextNo]),decideBinary,ite_eq_right stillWide]
  have front : d.1 = [] := by decide +kernel
  have tails : d.2.1 = [remote] := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  change probe ((d.1,d.2.1),wide) = _
  rw [front,tails]
  exact answer

end CanonicalResidual.ProjectionWidth.SharedProduct

#print axioms CanonicalResidual.ProjectionWidth.SharedProduct.shared_context_changes_answer
#print axioms CanonicalResidual.ProjectionWidth.SharedProduct.shared_context_changes_representability
#print axioms CanonicalResidual.ProjectionWidth.SharedProduct.semantic_deletion_without_pins
#print axioms CanonicalResidual.ProjectionWidth.SharedProduct.independent_ternary_can_leave_a_probe_unknown
