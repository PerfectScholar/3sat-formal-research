import ResidualBinaryFrameRollingSolver

/-! The complete normalized product has intrinsic size on a fixed binary frame. -/
namespace CanonicalResidual.BinaryFrameMonomials.Rolling

open Cslib.Logic.PL Cslib.Complexity

theorem flip_no_changes (base : List Nat) : flip base ([] : Monomial).contains = base.contains := by
  funext v
  change base.contains v + false = base.contains v
  cases base.contains v <;> rfl

theorem revise_closed (f : CNF Nat) (base names : List Nat) (p : Polynomial) (e : Eqn) :
    ClosedKeys f base names (revise (ctx f base names) p e) := by
  unfold revise
  split
  · simp [ClosedKeys]
  · exact normalized_keys_closed _ _ _ _

theorem ideal_closed {f : CNF Nat} {base names : List Nat} (centered : f.eval base.contains = true)
    (es : XORSAT.System) : ClosedKeys f base names (ideal (ctx f base names) es) := by
  cases es using List.reverseRecOn with
  | nil =>
    change ClosedKeys f base names [[]]
    refine ⟨by simp,?_⟩
    intro m hit
    obtain rfl := List.mem_singleton.mp hit
    refine ⟨[],by simp [closure],?_⟩
    rwa [flip_no_changes]
  | append_singleton pre e _ =>
    simpa only [ideal,List.foldl_append,List.foldl_cons,List.foldl_nil] using
      revise_closed f base names (ideal (ctx f base names) pre) e

theorem ideal_perm_of_holds {f : CNF Nat} {base names : List Nat} {es ds : XORSAT.System}
    (width : ∀ r ∈ f, r.length ≤ 2) (centered : f.eval base.contains = true)
    (frameScope : f.vars ⊆ names) (esScope : ∀ e ∈ es, e.vars ⊆ names) (dsScope : ∀ e ∈ ds, e.vars ⊆ names)
    (equiv : ∀ a, f.eval (flip base a) = true → (es.Holds (flip base a) ↔ ds.Holds (flip base a))) :
    (ideal (ctx f base names) es).Perm (ideal (ctx f base names) ds) := by
  apply closed_keys_perm (ideal_closed centered es) (ideal_closed centered ds)
  intro a live
  apply Bool.eq_iff_iff.mpr
  exact (ideal_exact width centered frameScope esScope live).trans
    ((equiv a live).trans (ideal_exact width centered frameScope dsScope live).symm)

theorem ideal_perm_of_perm {f : CNF Nat} {base names : List Nat} {es ds : XORSAT.System}
    (width : ∀ r ∈ f, r.length ≤ 2) (centered : f.eval base.contains = true)
    (frameScope : f.vars ⊆ names) (esScope : ∀ e ∈ es, e.vars ⊆ names) (reordered : es.Perm ds) :
    (ideal (ctx f base names) es).Perm (ideal (ctx f base names) ds) := by
  apply ideal_perm_of_holds width centered frameScope esScope
    (fun e he => esScope e (reordered.mem_iff.mpr he))
  intro a _
  exact ⟨fun lhs e h => lhs e (reordered.mem_iff.mpr h),fun rhs e h => rhs e (reordered.mem_iff.mp h)⟩

theorem run_none_of_full_size {c : Context} {es : XORSAT.System} {limit : Nat}
    (large : limit+1 < (ideal c es).length) : run (c,limit) es = none := by
  cases got : run (c,limit) es with
  | none => rfl
  | some result =>
    have fit := (run_fits _ es result got).1
    rw [← run_traces got] at fit
    exact (Nat.not_le_of_lt large fit).elim

end CanonicalResidual.BinaryFrameMonomials.Rolling
