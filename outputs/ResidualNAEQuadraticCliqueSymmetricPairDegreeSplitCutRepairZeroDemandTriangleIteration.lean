import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairZeroDemandTriangleClean

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.ZeroDemand

set_option maxHeartbeats 2600000

def nextCenter (q : Network) : Option Nat :=
  (names q).find? fun v => (eliminateClean v q).isSome

def advance (q : Network) : Network :=
  match nextCenter q with
  | none => q
  | some v => (eliminateClean v q).getD q

def Fixed (q : Network) : Prop := ∀ v ∈ names q, eliminateClean v q = none

def rank (q : Network) : Nat := (names q).toFinset.card

def normalize (q : Network) : Network := advance^[ (names q).length ] q

theorem next_none_iff (q : Network) : nextCenter q = none ↔ Fixed q := by
  simp only [nextCenter,List.find?_eq_none,Fixed]
  constructor
  · intro absent v hv
    have h := absent v hv
    cases eq : eliminateClean v q <;> simp [eq] at h ⊢
  · intro fixed v hv
    simp [fixed v hv]

theorem step_cases (q : Network) :
    Fixed q ∧ advance q = q ∨
      ∃ v ∈ names q, eliminateClean v q = some (advance q) := by
  cases picked : nextCenter q with
  | none =>
    exact .inl ⟨(next_none_iff q).mp picked,by simp [advance,picked]⟩
  | some v =>
    have seen : v ∈ names q := List.mem_of_find?_eq_some picked
    have can : (eliminateClean v q).isSome = true :=
      List.find?_some (p := fun v => (eliminateClean v q).isSome) picked
    cases out : eliminateClean v q with
    | none => simp [out] at can
    | some p =>
      exact .inr ⟨v,seen,by simp [advance,picked,out]⟩

theorem fixed_advance {q : Network} (h : Fixed q) : advance q = q := by
  simp [advance,(next_none_iff q).mpr h]

theorem advance_exact (q : Network) :
    (∃ s : Nat → Bool, violates q s) ↔ ∃ s : Nat → Bool, violates (advance q) s := by
  rcases step_cases q with ⟨_,same⟩ | ⟨_,_,hit⟩
  · rw [same]
  · exact eliminate_clean_exact hit

theorem advance_names (q : Network) : names (advance q) ⊆ names q := by
  rcases step_cases q with ⟨_,same⟩ | ⟨_,_,hit⟩
  · rw [same]
  · exact (clean_elimination_names hit).1

theorem advance_rank {q : Network} (more : ¬ Fixed q) : rank (advance q) < rank q := by
  rcases step_cases q with ⟨fixed,_⟩ | ⟨v,seen,hit⟩
  · exact False.elim (more fixed)
  · exact clean_elimination_strict hit seen

theorem advance_size (q : Network) :
    (advance q).1.length = q.1.length ∧ (advance q).2.length ≤ q.2.length+3 := by
  rcases step_cases q with ⟨_,same⟩ | ⟨_,_,hit⟩
  · simp [same]
  · exact clean_elimination_size hit

theorem advance_weight {q : Network} {limit : Nat} (fit : BoundedWeights q limit) :
    BoundedWeights (advance q) (2*limit) := by
  rcases step_cases q with ⟨_,same⟩ | ⟨_,_,hit⟩
  · rw [same]
    exact ⟨fun d hd => (fit.1 d hd).trans (by omega),fun w hw => (fit.2 w hw).trans (by omega)⟩
  · exact clean_elimination_weight hit fit

private theorem fixed_iterate {q : Network} (h : Fixed q) (n : Nat) :
    advance^[n] q = q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,fixed_advance h]

theorem fixed_after_rank (n : Nat) (q : Network) (room : rank q ≤ n) :
    Fixed (advance^[n] q) := by
  induction n generalizing q with
  | zero =>
    have empty : (names q).toFinset = ∅ := Finset.card_eq_zero.mp (by omega : rank q = 0)
    intro v seen
    change v ∈ names q at seen
    have here := List.mem_toFinset.mpr seen
    rw [empty] at here
    simp at here
  | succ n ih =>
    by_cases fixed : Fixed q
    · rwa [fixed_iterate fixed]
    · rw [Function.iterate_succ_apply]
      exact ih (advance q) (by have := advance_rank fixed; omega)

theorem normalize_fixed (q : Network) : Fixed (normalize q) :=
  fixed_after_rank _ q (List.toFinset_card_le (names q))

theorem normalize_exact (q : Network) :
    (∃ s : Nat → Bool, violates q s) ↔ ∃ s : Nat → Bool, violates (normalize q) s := by
  have all (n : Nat) : (∃ s : Nat → Bool, violates q s) ↔ ∃ s : Nat → Bool, violates (advance^[n] q) s := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (advance_exact _)
  exact all _

structure LoopBounds (seed : Network) (i : Nat) (state : Network) (initialWeight : Nat) : Prop where
  names_subset : names state ⊆ names seed
  demand_count : state.1.length = seed.1.length
  wire_count : state.2.length ≤ seed.2.length+3*i
  weight : BoundedWeights state (2^i*initialWeight)

theorem loop_bounds_base {q : Network} {weight : Nat} (h : BoundedWeights q weight) : LoopBounds q 0 q weight := by
  refine ⟨fun _ hx => hx,rfl,by simp,?_⟩
  simpa only [pow_zero,one_mul] using h

theorem loop_bounds_advance {q state : Network} {i weight : Nat} (h : LoopBounds q i state weight) :
    LoopBounds q (i+1) (advance state) weight := by
  have count := advance_size state
  have wires := h.wire_count
  refine ⟨fun _ hx => h.names_subset (advance_names state hx),count.1.trans h.demand_count,by omega,?_⟩
  have w := advance_weight h.weight
  simpa only [pow_succ',Nat.mul_assoc] using w

theorem iterate_bounds {q : Network} {weight : Nat} (fit : BoundedWeights q weight) (i : Nat) :
    LoopBounds q i (advance^[i] q) weight := by
  induction i with
  | zero => exact loop_bounds_base fit
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact loop_bounds_advance ih

#print axioms normalize_fixed
#print axioms normalize_exact
#print axioms iterate_bounds

end ZeroDemand
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
