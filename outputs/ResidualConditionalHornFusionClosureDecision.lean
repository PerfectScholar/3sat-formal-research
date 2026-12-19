import ResidualConditionalHornFusionClosure

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 3700000

def subsumes (q r : Row) : Bool := q.all r.contains

def remaining (f g : Rows) : Rows :=
  f.filter (fun r => !(g.any (fun q => subsumes q r)))

def reduced (f g : Rows) : Rows := g ++ remaining f g

theorem subsumes_exact {q r : Row} : subsumes q r = true ↔ q ⊆ r := by
  constructor
  · intro yes l used
    exact List.contains_iff_mem.mp (List.all_eq_true.mp yes l used)
  · intro sub
    exact List.all_eq_true.mpr (fun l used => List.contains_iff_mem.mpr (sub used))

theorem subsumes_sound {q r : Row} {a : Nat → Bool} (proof : subsumes q r = true)
    (qTrue : q.eval a = true) : r.eval a = true := by
  obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp qTrue
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,subsumes_exact.mp proof used,yes⟩

theorem reduced_exact {f g : Rows} {a : Nat → Bool}
    (known : f.eval a = true → g.eval a = true) : (reduced f g).eval a = true ↔ f.eval a = true := by
  rw [reduced,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨facts,still⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    cases hit : g.any (fun q => subsumes q r)
    · apply (CNF.eval_eq_true_iff ..).mp still
      exact List.mem_filter.mpr ⟨used,by simp [hit]⟩
    · obtain ⟨q,membership,proof⟩ := List.any_eq_true.mp hit
      exact subsumes_sound proof ((CNF.eval_eq_true_iff ..).mp facts _ membership)
  · intro original
    exact ⟨known original,(CNF.eval_eq_true_iff ..).mpr
      (fun r used => (CNF.eval_eq_true_iff ..).mp original r (List.mem_filter.mp used).1)⟩

private theorem model_keeps {f : Rows} {a : Nat → Bool} (known : f.eval a = true) :
    (close (prepare f)).eval a = true := after_sound known _

theorem close_reduce_exact (f : Rows) (a : Nat → Bool) :
    (reduced f (close (prepare f))).eval a = true ↔ f.eval a = true :=
  reduced_exact model_keeps

theorem reduce_to_binary {f : Rows} (covered : ∀ r ∈ f,2 < r.length →
    ∃ q ∈ close (prepare f),q ⊆ r) :
    ∀ r ∈ reduced f (close (prepare f)),r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with simplified | old
  · exact close_width f r simplified
  · by_contra! wide
    obtain ⟨q,found,includes⟩ := covered r (List.mem_filter.mp old).1 wide
    have clash : ((close (prepare f)).any (fun q => subsumes q r)) = true :=
      List.any_eq_true.mpr ⟨q,found,subsumes_exact.mpr includes⟩
    have rejected := (List.mem_filter.mp old).2
    simp only [clash,Bool.not_true,Bool.false_eq_true] at rejected

def finish (f g : Rows) : Option Bool :=
  if TwoSAT.solve g then TwoTerminal.finishBinary (reduced f g) else some false

def attempt (f : Rows) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then finish f (close (prepare f)) else none

theorem attempt_exact {f : Rows} {b : Bool} (answer : attempt f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold attempt at answer
  split at answer
  next valid =>
    have width : WidthThree f := fun r hr => of_decide_eq_true (List.all_eq_true.mp valid r hr)
    change b = true ↔ WidthThree f ∧ f.Satisfiable
    rw [and_iff_right width]
    unfold finish at answer
    split at answer
    · exact (TwoTerminal.finishBinary_sound answer).trans (exists_congr (close_reduce_exact f))
    next no =>
      obtain rfl := (Option.some.inj answer).symm
      refine iff_of_false Bool.false_ne_true ?_
      rintro ⟨a,model⟩
      exact no ((TwoSAT.solve_eq_true_iff _).mpr ⟨close_width f,⟨a,model_keeps model⟩⟩)
  · contradiction

theorem attempt_total_of_covered {f : Rows} (shape : WidthThree f)
    (covered : ∀ r ∈ f,2 < r.length → ∃ q ∈ close (prepare f),q ⊆ r) :
    (attempt f).isSome = true := by
  unfold attempt
  have guard : f.all (fun r => decide (r.length ≤ 3)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (shape r hr))
  rw [ite_eq_left guard]
  unfold finish
  split
  · have thin := reduce_to_binary covered
    have yes : (reduced f (close (prepare f))).all (fun r => decide (r.length ≤ 2)) = true :=
      List.all_eq_true.mpr (fun r hr => decide_eq_true (thin r hr))
    let g := reduced f (close (prepare f))
    change (if g.all (fun r => decide (r.length ≤ 2)) then some (TwoSAT.solve g) else none).isSome = true
    exact congrArg Option.isSome (ite_eq_left yes)
  · rfl

def solve (f : Rows) : Option Bool :=
  (attempt f).orElse (fun _ => PairedLadder.Fuse.solve f)

theorem solve_exact {f : Rows} {b : Bool} (answer : solve f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : attempt f with
  | none => exact PairedLadder.Fuse.solve_exact (by simpa [solve,h] using answer)
  | some c => exact attempt_exact (h.trans (by simpa [solve,h] using answer))

#print axioms reduced_exact
#print axioms close_reduce_exact
#print axioms reduce_to_binary
#print axioms attempt_exact
#print axioms attempt_total_of_covered
#print axioms solve_exact

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure
