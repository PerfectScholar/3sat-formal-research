import ResidualColourPairRigidSelectorProjectedHull
import ResidualColourPairRigidSelectorBinaryInterfaceControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection

private def wire (u v : Nat) (opposite : Bool) : CNF Nat :=
  [[(u,false),(v,!opposite)],[(u,true),(v,opposite)]]

private def link : CNF Nat := wire 0 3 false ++ wire 1 4 false

private def parity (opposite : Bool) : XORSAT.System :=
  [⟨[0,1,2],false⟩,⟨[3,4,5],opposite⟩]

private def guard : Clause Nat := [(2,true),(5,true)]

private def guarded (opposite : Bool) : Mixed := (parity opposite,link ++ [guard])

private def signed (opposite : Bool) : Mixed := (parity opposite,link ++ wire 2 5 true)

private theorem wire_exact (a : Nat → Bool) (u v : Nat) (s : Bool) :
    (wire u v s).eval a = true ↔ a v = (a u ^^ s) := by
  cases hu : a u <;> cases hv : a v <;> cases s <;>
    simp [wire,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,hu,hv]

private theorem transfer {a : Nat → Bool} {s : Bool} (rows : (parity s).Holds a) (links : link.eval a = true) :
    a 5 = (a 2 ^^ s) := by
  have first := rows ⟨[0,1,2],false⟩ (by simp [parity])
  have second := rows ⟨[3,4,5],s⟩ (by simp [parity])
  have both := Bool.and_eq_true_iff.mp (show ((wire 0 3 false).eval a &&
      (wire 1 4 false).eval a) = true from by simpa only [link,CNF.eval_append] using links)
  have h03 : a 3 = a 0 := by simpa using (wire_exact a 0 3 false).mp both.1
  have h14 : a 4 = a 1 := by simpa using (wire_exact a 1 4 false).mp both.2
  have cancel (p q x y b : Bool) :
      p + (q + x) = false → p + (q + y) = b → y = (x ^^ b) := by
    cases p <;> cases q <;> cases x <;> cases y <;> cases b <;> decide
  exact cancel _ _ _ _ _ (by simpa [AffineEquation.Holds] using first)
    (by simpa [AffineEquation.Holds,h03,h14] using second)

theorem guard_from_joint {a : Nat → Bool} (rows : (parity true).Holds a) (links : link.eval a = true) :
    guard.eval a = true := by
  have h := transfer rows links
  cases v : a 2 <;> simp_all [guard,Literal.eval,Clause.eval_cons,Clause.eval_nil]

theorem guard_unforced_by_parity : ∃ a, (parity true).Holds a ∧ guard.eval a = false := by
  refine ⟨fun v => v == 3,?_,by decide⟩
  intro e he
  simp only [parity,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl <;> decide

private theorem mix_affine (g : XORSAT.System) {a b c : Nat → Bool}
    (aa : g.Holds a) (bb : g.Holds b) (cc : g.Holds c) :
    g.Holds (fun v => a v + b v + c v) := by
  have sum (vs : List Nat) : (vs.map (fun v => a v + b v + c v)).sum =
      (vs.map a).sum + (vs.map b).sum + (vs.map c).sum := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      ac_rfl
  intro e used
  change (e.vars.map (fun v => a v + b v + c v)).sum = e.rhs
  rw [sum,show (e.vars.map a).sum = e.rhs from aa e used,
    show (e.vars.map b).sum = e.rhs from bb e used,show (e.vars.map c).sum = e.rhs from cc e used]
  cases e.rhs <;> decide

theorem guard_unforced_by_binary_affine_consequences :
    ∃ a : Nat → Bool, (∀ e : AffineEquation Nat,
      (∀ b : Nat → Bool, (guarded true).2.eval b = true → e.Holds b) → e.Holds a) ∧
      guard.eval a = false := by
  refine ⟨fun _ => false,?_,by decide⟩
  intro e consequence
  let a (v : Nat) := v == 2
  let b (v : Nat) := v == 5
  let c (v : Nat) := a v + b v
  have h1 : (guarded true).2.eval a = true := by decide
  have h2 : (guarded true).2.eval b = true := by decide
  have h3 : (guarded true).2.eval c = true := by decide
  have forces (f : Nat → Bool) (model : (guarded true).2.eval f = true) :
      AffineSystem.Holds ([e] : XORSAT.System) f := by
    intro r hr
    have id : r = e := List.mem_singleton.mp hr
    subst r
    exact consequence f model
  have combo := mix_affine [e] (forces a h1) (forces b h2) (forces c h3)
  have same : (fun v => a v + b v + c v) = fun _ => false := by
    funext v
    dsimp only [c]
    cases (a v + b v) <;> rfl
  have zero : AffineSystem.Holds [e] (fun _ => false) := by rw [← same]; exact combo
  exact zero e (by simp)

theorem guarded_same_sat : Satisfiable (guarded false) := by
  refine ⟨fun v => ([0,2,3,5] : List Nat).contains v,?_,by decide⟩
  intro e he
  simp only [guarded,parity,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl <;> decide

theorem signed_sat : Satisfiable (signed true) := by
  refine ⟨fun v => v == 5,?_,by decide⟩
  intro e he
  simp only [signed,parity,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl <;> decide

theorem signed_unsat : ¬ Satisfiable (signed false) := by
  rintro ⟨a,rows,all⟩
  have facts : link.eval a = true ∧ (wire 2 5 true).eval a = true := by simpa [signed,CNF.eval_append] using all
  have fixed : a 5 = a 2 := by simpa using transfer rows facts.1
  have flipped := (wire_exact a 2 5 true).mp facts.2
  rw [fixed] at flipped
  cases v : a 2 <;> simp [v] at flipped

private def privateParity : Mixed :=
  ([⟨[0,1,2],true⟩], [[(0,true),(4,true)],[(1,true),(5,true)],[(2,true),(6,true)]])

/-- info: (none, some true) -/
#guard_msgs in
#eval (Direct.attempt 1 4 privateParity,Projected.attempt privateParity)

/-- info: (none, none, none, some true, none, some true, some false) -/
#guard_msgs in
#eval (Direct.attempt 1 4 (guarded true),Direct.attempt 1 4 (signed true),Direct.attempt 1 4 (signed false),
  Projected.attempt (guarded true),Projected.attempt (guarded false),
  Projected.attempt (signed true),Projected.attempt (signed false))

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves BinaryInterface.Controls.cyclic_entry_regression.1,
    attempt_preserves BinaryInterface.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Controls
