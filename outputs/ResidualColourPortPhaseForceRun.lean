import ResidualColourPortPhaseForce

namespace CanonicalResidual.ColourApexFold.PortPhaseForce

open PairQuotient (ScopedEdges Within candidates potential normalize fuel pool mem_pool mem_candidates)

def run (g : Graph) : Graph := step^[fuel g] (normalize g)

theorem step_within {g st : Graph} (valid : Within g (some st)) : Within g (some (step st)) := by
  intro h done
  obtain rfl := (Option.some.inj done).symm
  have before := valid st rfl
  rcases step_progress st with same | ⟨names,edges,_⟩
  · rw [same]
    exact before
  · have inside := names.trans before.1
    exact ⟨inside,edges.trans (PairQuotient.pool_sublist inside)⟩

theorem iterate_within (g : Graph) (n : Nat) : Within g (some (step^[n] (normalize g))) := by
  induction n with
  | zero => exact PairQuotient.initial_within g
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_within ih

theorem step_scoped {g : Graph} (valid : ScopedEdges g) : ScopedEdges (step g) := by
  rcases step_progress g with same | ⟨_,edges,_⟩
  · rwa [same]
  · intro e used
    obtain ⟨first,last,_⟩ := mem_pool.mp (edges.subset used)
    exact ⟨first,last⟩

theorem iterate_scoped (g : Graph) (n : Nat) : ScopedEdges (step^[n] (normalize g)) := by
  induction n with
  | zero => exact PairQuotient.normalize_scoped g
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_scoped ih

theorem iterate_exact (g : Graph) (n : Nat) : Colourable (step^[n] (normalize g)) 3 ↔ Colourable g 3 := by
  induction n with
  | zero => exact PairQuotient.normalize_exact g 3
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_exact (iterate_scoped g n)).trans ih

theorem run_exact (g : Graph) : Colourable (run g) 3 ↔ Colourable g 3 := iterate_exact g (fuel g)

private theorem stable_after (g : Graph) {n : Nat} (bound : potential g < n) :
    step (step^[n] g) = step^[n] g := by
  induction n generalizing g with
  | zero => exact (Nat.not_lt_zero _ bound).elim
  | succ n ih =>
    rcases step_progress g with same | ⟨_,_,less⟩
    · rw [Function.iterate_fixed same,same]
    · rw [Function.iterate_succ_apply]
      exact ih (step g) (by omega)

theorem run_fixed (g : Graph) : step (run g) = run g := by
  apply stable_after
  have cap := (List.length_filter_le (PairQuotient.missing (normalize g)) (pool g.1)).trans
    (PairQuotient.pool_count g.1)
  change g.1.length + (candidates (normalize g)).length < 1 + g.1.length + g.1.length*g.1.length
  change (candidates (normalize g)).length ≤ g.1.length*g.1.length at cap
  omega

theorem fixed_has_no_refutation {g : Graph} (fixed : step g = g) : scan g = none := by
  cases found : scan g with
  | none => rfl
  | some learned =>
    have edit : enforce (g,learned) = g := by simpa only [step,found,Option.elim_some] using fixed
    have strict := (enforce_progress (scan_read found).1 learned.2).2.2
    have : potential (enforce (g,learned)) < potential g := by simpa only [Prod.eta] using strict
    rw [edit] at this
    exact (Nat.lt_irrefl _ this).elim

theorem run_exhausts (g : Graph) {e : Edge} (used : e ∈ candidates (run g))
    {r : List Nat} (region : r ∈ TilePartialScan.parts (TwoPortProjection.Discovery.frame (run g,e)))
    (same : Bool) :
    rejects ((TwoPortProjection.interior (run g) e r,e),same) = false := by
  have finished : scan (run g) = none := fixed_has_no_refutation (run_fixed g)
  have result := List.findSome?_eq_none_iff.mp finished e used
  have absent : atPair (run g,e) = none := by
    cases h : atPair (run g,e) <;> simp [h] at result ⊢
  exact at_pair_exhausts absent region same

end CanonicalResidual.ColourApexFold.PortPhaseForce
