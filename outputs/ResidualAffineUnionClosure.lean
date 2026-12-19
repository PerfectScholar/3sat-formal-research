import ResidualRelativeAffineUnion

/-! Iteratively adjoin an affine factor and reconsider those still pending. -/
namespace CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open PrivateXORProjection (Loads)

def pick (s : State) : Option Loads := s.2.find? fun f => (convert (s.1.1,f)).isSome

def pending (p : List Loads × Loads) : List Loads := p.1.filter fun f => decide (f ≠ p.2)

def insert (s : State) (f : Loads) : State :=
  (((convert (s.1.1,f)).getD [] ++ s.1.1,s.1.2),pending (s.2,f))

def step (s : State) : State := (pick s).elim s (insert s)

theorem pick_mem {s : State} {f : Loads} (hit : pick s = some f) : f ∈ s.2 :=
  List.mem_of_find?_eq_some hit

theorem pick_convert {s : State} {f : Loads} (hit : pick s = some f) : ∃ G, convert (s.1.1,f) = some G := by
  have ok := List.find?_some hit
  cases h : convert (s.1.1,f) with
  | none => simp [h] at ok
  | some G => exact ⟨G,rfl⟩

theorem pending_sublist (p : List Loads × Loads) : (pending p).Sublist p.1 := List.filter_sublist

theorem pending_short {fs : List Loads} {f : Loads} (hit : f ∈ fs) : (pending (fs,f)).length < fs.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨f,hit,by simp⟩

theorem step_exact (s : State) (a : Assignment) : Holds (step s) a ↔ Holds s a := by
  cases picked : pick s with
  | none => simp only [step,picked,Option.elim_none]
  | some f =>
    obtain ⟨G,found⟩ := pick_convert picked
    have state : step s = ((G ++ s.1.1,s.1.2),pending (s.2,f)) := by simp [step,picked,insert,found]
    rw [state]
    simp only [Holds,AffineUnitPropagation.Holds,AffineSystem.Holds,List.forall_mem_append]
    constructor
    · rintro ⟨⟨⟨rows,board⟩,plain⟩,others⟩
      refine ⟨⟨board,plain⟩,fun g hg => ?_⟩
      by_cases same : g = f
      · subst g
        exact (convert_exact found board).mp rows
      · exact others g (List.mem_filter.mpr ⟨hg,decide_eq_true same⟩)
    · rintro ⟨⟨board,plain⟩,all⟩
      exact ⟨⟨⟨(convert_exact found board).mpr (all f (pick_mem picked)),board⟩,plain⟩,
        fun g hg => all g ((pending_sublist (s.2,f)).subset hg)⟩

theorem step_sublist (s : State) : (step s).2.Sublist s.2 := by
  cases h : pick s with
  | none => simp [step,h]
  | some f => exact show (step s).2.Sublist s.2 from by simpa [step,h,insert] using pending_sublist (s.2,f)

theorem step_short {s : State} (changes : step s ≠ s) : (step s).2.length < s.2.length := by
  cases h : pick s with
  | none => exact (changes (by simp [step,h])).elim
  | some f => simpa [step,h,insert] using pending_short (pick_mem h)

theorem iterate_exact (s : State) (i : Nat) (a : Assignment) : Holds (step^[i] s) a ↔ Holds s a := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',step_exact,ih]

private theorem fixed_after (s : State) (i : Nat) (budget : s.2.length ≤ i) : step (step^[i] s) = step^[i] s := by
  induction i generalizing s with
  | zero =>
    change step s = s
    by_contra changes
    have short := step_short changes
    omega
  | succ i ih =>
    by_cases fixed : step s = s
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · rw [Function.iterate_succ_apply]
      exact ih _ (by have short := step_short fixed; omega)

def close (s : State) : State := step^[s.2.length] s

theorem close_exact (s : State) (a : Assignment) : Holds (close s) a ↔ Holds s a := iterate_exact s _ a

theorem close_fixed (s : State) : step (close s) = close s := fixed_after s _ le_rfl

theorem fixed_no_conversion (s : State) : step s = s ↔ ∀ f ∈ s.2, convert (s.1.1,f) = none := by
  constructor
  · intro fixed f mem
    have h : pick s = none := by
      cases h : pick s with
      | none => rfl
      | some g =>
        have short := pending_short (pick_mem h)
        have same : (pending (s.2,g)).length = s.2.length := by
          simpa [step,h,insert] using congrArg (fun t : State => t.2.length) fixed
        exact (Nat.ne_of_lt short same).elim
    have denied := List.find?_eq_none.mp h f mem
    cases answer : convert (s.1.1,f) <;> simp [answer] at denied ⊢
  · intro unavailable
    have h : pick s = none := List.find?_eq_none.mpr fun f mem => by simp [unavailable f mem]
    simp [step,h]

def decideClosed (s : State) : Option Bool := if s.2.isEmpty then decideJoined s else Binary.solve s

theorem decideClosed_exact {s : State} {b : Bool} (hit : decideClosed s = some b) : b = true ↔ Satisfiable s := by
  unfold decideClosed at hit
  split at hit
  · exact decideJoined_exact hit
  · exact Binary.solve_exact hit

theorem decideClosed_affine_only {s : State} (empty : s.2 = []) (plain : s.1.2 = []) :
    decideClosed s = some (XORSAT.solve (joined s).1) := by
  have good : ready s = true := by simp [ready,empty]
  simpa [decideClosed,empty] using decideJoined_affine_only good plain

def solve (s : State) : Option Bool := decideClosed (close (Propagation.strengthen s))

theorem solve_exact {s : State} {b : Bool} (hit : solve s = some b) : b = true ↔ Satisfiable s :=
  (decideClosed_exact hit).trans (exists_congr fun a =>
    (close_exact (Propagation.strengthen s) a).trans (Propagation.strengthen_exact s a))

end CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure

#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.close_exact
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.close_fixed
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.fixed_no_conversion
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.solve_exact
