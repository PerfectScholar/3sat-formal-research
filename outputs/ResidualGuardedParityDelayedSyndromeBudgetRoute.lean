import ResidualGuardedParityDelayedSyndromeReduced

/-! Exact symbolic table budgets and their behavior under guard descent. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

open AffineRows (Equations)

namespace Symbolic

theorem optionProduct_cons (f : Factor) (fs : Body) :
    optionProduct (f::fs) = f.2.length * optionProduct fs := rfl

/-- The construction processes suffixes first, including the one-piece empty suffix. -/
def suffixBudget : Body → Nat
  | [] => 1
  | f::fs => max (optionProduct (f::fs)) (suffixBudget fs)

theorem product_le_suffixBudget (fs : Body) : optionProduct fs ≤ suffixBudget fs := by
  cases fs with
  | nil => decide
  | cons f fs => exact Nat.le_max_left _ _

theorem build_budget (G : Equations) (budget : Nat) (fs : Body) :
    match build G budget fs with
    | none => budget < suffixBudget fs
    | some C => C.length = optionProduct fs ∧ suffixBudget fs ≤ budget := by
  induction fs with
  | nil =>
    by_cases zero : budget = 0
    · subst budget
      simp [build, suffixBudget]
    · simp [build, zero, suffixBudget, optionProduct]
      omega
  | cons f fs ih =>
    cases hit : build G budget fs with
    | none =>
      simp only [hit] at ih
      simpa only [build, hit, Option.bind_none, suffixBudget] using
        ih.trans_le (Nat.le_max_right (optionProduct (f::fs)) _)
    | some C =>
      simp only [hit] at ih
      obtain ⟨count, fitsTail⟩ := ih
      by_cases fitsHead : f.2.length * C.length ≤ budget
      · simp only [build, hit, Option.bind_some, ite_eq_left fitsHead]
        refine ⟨by simp [merge_length, localCover, count, optionProduct_cons], ?_⟩
        exact Nat.max_le.mpr ⟨by simpa only [optionProduct_cons, ← count] using fitsHead, fitsTail⟩
      · simp only [build, hit, Option.bind_some, ite_eq_right fitsHead]
        have overflow : budget < optionProduct (f::fs) := by
          rw [optionProduct_cons, ← count]
          exact Nat.lt_of_not_ge fitsHead
        exact overflow.trans_le (Nat.le_max_left _ _)

private theorem suffixBudget_append_one (fs : Body) (f : Factor) (one : f.2.length = 1) :
    suffixBudget (fs ++ [f]) = suffixBudget fs := by
  induction fs with
  | nil => simp [suffixBudget, optionProduct, one]
  | cons g fs ih =>
    simp only [List.cons_append, suffixBudget, ih]
    simp [optionProduct, List.map_append, one]

theorem trySolve_none_iff (G : Equations) (fs : Body) :
    trySolve G fs = none ↔ allowance G fs < suffixBudget fs := by
  have completeBudget : suffixBudget (SignatureImage.complete G fs) = suffixBudget fs :=
    suffixBudget_append_one fs (free G fs) rfl
  have checked := build_budget G (allowance G fs) (SignatureImage.complete G fs)
  rw [completeBudget] at checked
  unfold trySolve
  cases hit : build G (allowance G fs) (SignatureImage.complete G fs) with
  | none =>
    simp only [hit] at checked
    exact ⟨fun _ => checked, fun _ => rfl⟩
  | some C =>
    simp only [hit] at checked
    simp [Nat.not_lt.mpr checked.2]

end Symbolic

private theorem product_option_counts (G : Equations) (fs : Body) (base : Nat) :
    (SignatureImage.product G fs base).map (fun f => f.2.length) = fs.map (fun f => f.2.length) := by
  induction fs generalizing base with
  | nil => rfl
  | cons f fs ih =>
    simp only [SignatureImage.product,List.zipIdx_cons,List.map_cons,SignatureImage.factor,List.length_map]
    exact congrArg (List.cons f.2.length) (ih (base+1))

private theorem selectBlock_option_counts (G : Equations) (fs : Body) :
    ∃ n ≤ 1,
      (selectBlock G fs).2.map (fun f => f.2.length) =
        (fs.map (fun f => f.2.length)) ++ List.replicate n 1 := by
  unfold selectBlock
  dsimp only
  split
  · exact ⟨0,by decide,by simp⟩
  · split
    · refine ⟨1,by decide,?_⟩
      unfold imageBlock SignatureImage.compile
      rw [product_option_counts]
      simp [SignatureImage.complete,free]
    · exact ⟨0,by decide,by simp⟩

theorem Descent.option_counts {p q : BlockPacket} {k : Nat} (path : Descent p k q) :
    ∃ n ≤ k, (q.2.map (fun f => f.2.length)) =
      (p.2.map (fun f => f.2.length)) ++ List.replicate n 1 := by
  induction path with
  | fixed => exact ⟨0,le_rfl,by simp⟩
  | step p _ _ ih =>
    obtain ⟨n,nAtMost,eq⟩ := ih
    obtain ⟨added,addedAtMost,one⟩ := selectBlock_option_counts p.1 p.2
    refine ⟨added+n,by omega,?_⟩
    rw [eq,one,List.append_assoc,List.replicate_add]

theorem settle_option_product (G : Equations) (fs : Body) :
    Symbolic.optionProduct (settle (G,fs)).2 = Symbolic.optionProduct fs := by
  obtain ⟨_,path⟩ := settle_descent (G,fs)
  obtain ⟨n,_,eq⟩ := path.option_counts
  simp [Symbolic.optionProduct,eq,List.prod_append,List.prod_replicate]

theorem settle_allowance_le (G : Equations) (fs : Body) :
    Symbolic.allowance (settle (G,fs)).1 (settle (G,fs)).2 ≤
      1 + 2 * G.length + fs.length + (fs.map (fun f => f.2.length)).sum := by
  obtain ⟨steps,path⟩ := settle_descent (G,fs)
  obtain ⟨n,atMost,eq⟩ := path.option_counts
  have descent := path.count
  change steps + (settle (G,fs)).1.length ≤ G.length at descent
  have length : (settle (G,fs)).2.length = fs.length+n := by
    simpa only [List.length_map,List.length_append,List.length_replicate] using congrArg List.length eq
  unfold Symbolic.allowance
  rw [length,eq,List.sum_append,List.sum_replicate]
  simp
  omega

theorem settle_symbolic_none (G : Equations) (fs : Body)
    (overflow : 1 + 2 * G.length + fs.length + (fs.map (fun f => f.2.length)).sum <
      Symbolic.optionProduct fs) :
    Symbolic.trySolve (settle (G,fs)).1 (settle (G,fs)).2 = none := by
  apply (Symbolic.trySolve_none_iff ..).mpr
  apply (settle_allowance_le G fs).trans_lt
  rw [← settle_option_product G fs] at overflow
  exact overflow.trans_le (Symbolic.product_le_suffixBudget _)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic.trySolve_none_iff
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.settle_symbolic_none
