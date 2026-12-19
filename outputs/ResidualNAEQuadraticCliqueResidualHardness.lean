import ResidualNAEQuadraticCliqueResidualNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Residual

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible)

set_option maxHeartbeats 5600000
attribute [local irreducible] ComputableInPolyTime

private abbrev Q := encQuery
private abbrev B := encBool
private abbrev R := encPair (encOption B) Q

theorem closed_mem_NP : ClosedFeasible ∈ NP Q :=
  mem_NP_of_guard closed_check_poly feasible_mem_NP
    (fun q => and_congr (closed_check_exact q).symm Iff.rfl)

theorem unresolved_mem_NP : UnresolvedFeasible ∈ NP Q :=
  mem_NP_of_guard unresolved_check_poly feasible_mem_NP
    (fun q => and_congr (unresolved_check_exact q).symm Iff.rfl)

theorem closed_reduction : PolyTimeReducible encCNF Q NAEEUThreeSAT ClosedFeasible := by
  refine ⟨reduce ∘ source,reduce_poly.comp source_poly,fun f => ?_⟩
  change f ∈ NAEEUThreeSAT ↔ closed (reduce (source f)) ∧ Feasible (reduce (source f)).2
  rw [and_iff_right (reduce_closed (source_budget f)),reduce_exact,source_exact]

theorem closed_npComplete : NPComplete Q ClosedFeasible :=
  ⟨closed_mem_NP,NAEEUThreeSAT_npHard.trans closed_reduction⟩

theorem P_eq_NP_of_unresolved_solver (fallback : Query → Bool) (time : ComputableInPolyTime fallback Q B)
    (correct : ∀ q, unresolved q → (fallback q = true ↔ Feasible q.2))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  exact ⟨finish fallback ∘ source,(finish_poly time).comp source_poly,fun f =>
    ((finish_exact fallback correct (source_budget f)).trans (source_exact f)).symm⟩

theorem arbitrary_three_of_unresolved_solver (fallback : Query → Bool) (time : ComputableInPolyTime fallback Q B)
    (correct : ∀ q, unresolved q → (fallback q = true ↔ Feasible q.2)) :
    ∃ answer : CNF Nat → Bool, ComputableInPolyTime answer encCNF B ∧
      ∀ f, answer f = true ↔ f ∈ ThreeSAT := by
  obtain ⟨lower,lowerTime,lowerExact⟩ := NAEEUThreeSAT_npHard encCNF ThreeSAT ThreeSAT_npComplete.1
  refine ⟨finish fallback ∘ source ∘ lower,((finish_poly time).comp source_poly).comp lowerTime,fun f => ?_⟩
  exact ((finish_exact fallback correct (source_budget (lower f))).trans (source_exact _)).trans (lowerExact f).symm

theorem unresolved_mem_P_iff : UnresolvedFeasible ∈ P Q ↔ ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc := by
  constructor
  · intro h α enc
    obtain ⟨g,time,exactAnswer⟩ := mem_P.mp h
    refine P_eq_NP_of_unresolved_solver g time (fun q hq => ?_) enc
    exact (exactAnswer q).symm.trans (and_iff_right hq)
  · intro equal
    exact (equal Q).symm ▸ unresolved_mem_NP

def retarget (yes no : Query) (q : Query) : Query :=
  let r := prepare q
  match r.1 with
  | some true => yes
  | some false => no
  | none => r.2

private theorem retarget_poly (yes no : Query) : ComputableInPolyTime (retarget yes no) Q Q := by
  let outcome := (id' (encIn := B)).ite (const (encOut := Q) yes) (const no)
  have select := optionElimWithInput (body := fun (_ : Option Bool × Query) b => if b then yes else no)
    (fst (encOption B) Q) (snd (encOption B) Q) (outcome.comp (snd R B))
  exact (select.comp prepare_poly).of_enc_eq (fun q => by
    cases h : (prepare q).1 with
    | none => simp [retarget,h]
    | some b => cases b <;> simp [retarget,h])

theorem retarget_exact {yes no q : Query} (hy : unresolved yes ∧ Feasible yes.2)
    (hn : unresolved no ∧ ¬ Feasible no.2) (mass : Budget.mass q.2 ≤ 4*q.1) :
    unresolved (retarget yes no q) ∧ (Feasible (retarget yes no q).2 ↔ Feasible q.2) := by
  cases h : (prepare q).1 with
  | none =>
    rw [retarget,h]
    exact ⟨prepare_unresolved mass h,prepare_exact q⟩
  | some b =>
    cases b with
    | true =>
      have yesSource := (run_exact h).mp rfl
      rw [retarget,h]
      exact ⟨hy.1,iff_of_true hy.2 yesSource⟩
    | false =>
      have noSource : ¬ Feasible q.2 := fun sat => Bool.false_ne_true ((run_exact h).mpr sat)
      rw [retarget,h]
      exact ⟨hn.1,iff_of_false hn.2 noSource⟩

theorem unresolved_npComplete_of_opposite {yes no : Query}
    (hy : unresolved yes ∧ Feasible yes.2) (hn : unresolved no ∧ ¬ Feasible no.2) :
    NPComplete Q UnresolvedFeasible := by
  refine ⟨unresolved_mem_NP,NAEEUThreeSAT_npHard.trans ?_⟩
  refine ⟨retarget yes no ∘ source,(retarget_poly yes no).comp source_poly,fun f => ?_⟩
  obtain ⟨pending,preserves⟩ := retarget_exact hy hn (source_budget f)
  change f ∈ NAEEUThreeSAT ↔ unresolved (retarget yes no (source f)) ∧ Feasible (retarget yes no (source f)).2
  rw [and_iff_right pending,preserves,source_exact]

theorem opposite_unresolved_of_separation {α : Type} {enc : α ↪ List Bool} (separate : P enc ≠ NP enc) :
    (∃ yes : Query, unresolved yes ∧ Feasible yes.2) ∧ (∃ no : Query, unresolved no ∧ ¬ Feasible no.2) := by
  constructor
  · by_contra missing
    apply separate
    refine P_eq_NP_of_unresolved_solver (fun _ => false) (const false) (fun q hq => ?_) enc
    have impossible : ¬ Feasible q.2 := fun sat => missing ⟨q,hq,sat⟩
    simp [impossible]
  · by_contra missing
    classical
    apply separate
    refine P_eq_NP_of_unresolved_solver (fun _ => true) (const true) (fun q hq => ?_) enc
    have yes : Feasible q.2 := by_contra fun bad => missing ⟨q,hq,bad⟩
    simp [yes]

theorem unresolved_npComplete_of_separation {α : Type} {enc : α ↪ List Bool} (separate : P enc ≠ NP enc) :
    NPComplete Q UnresolvedFeasible := by
  obtain ⟨⟨_,yes⟩,⟨_,no⟩⟩ := opposite_unresolved_of_separation separate
  exact unresolved_npComplete_of_opposite yes no

private theorem P_eq_NP_of_large_default (k : Nat) (answer : Bool)
    (correct : ∀ q, unresolved q → k < (liveNames q.2.2).length → (answer = true ↔ Feasible q.2))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  let small (q : Query) := Iteration.terminalWithin k q.2
  have smallTime : ComputableInPolyTime small Q (encOption B) :=
    (Iteration.terminal_within_poly k).comp (snd encUnary encEnergy)
  have fallbackTime := optionGetDWithInput smallTime (const answer)
  apply P_eq_NP_of_unresolved_solver (fun q => (small q).getD answer) fallbackTime _ enc
  intro q pending
  cases hit : small q with
  | none =>
    have large := Iteration.terminal_within_none.mp hit
    simpa [hit] using correct q pending large
  | some b => simpa [hit] using Iteration.terminal_within_exact hit

theorem opposite_large_unresolved_of_separation {α : Type} {enc : α ↪ List Bool} (separate : P enc ≠ NP enc)
    (k : Nat) :
    (∃ yes : Query, unresolved yes ∧ k < (liveNames yes.2.2).length ∧ Feasible yes.2) ∧
      (∃ no : Query, unresolved no ∧ k < (liveNames no.2.2).length ∧ ¬ Feasible no.2) := by
  constructor
  · by_contra missing
    apply separate (P_eq_NP_of_large_default k false (fun q hq large => ?_) enc)
    have impossible : ¬ Feasible q.2 := fun sat => missing ⟨q,hq,large,sat⟩
    simp [impossible]
  · by_contra missing
    classical
    apply separate (P_eq_NP_of_large_default k true (fun q hq large => ?_) enc)
    have sat : Feasible q.2 := by_contra fun bad => missing ⟨q,hq,large,bad⟩
    simp [sat]

#print axioms closed_npComplete
#print axioms P_eq_NP_of_unresolved_solver
#print axioms arbitrary_three_of_unresolved_solver
#print axioms unresolved_mem_P_iff
#print axioms retarget_exact
#print axioms unresolved_npComplete_of_opposite
#print axioms opposite_unresolved_of_separation
#print axioms unresolved_npComplete_of_separation
#print axioms opposite_large_unresolved_of_separation

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Residual
