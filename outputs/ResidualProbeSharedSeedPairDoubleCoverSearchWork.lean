import ResidualProbeSharedSeedPairDoubleCoverSearchResources

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def transitionCharges (charge : SearchQuery → Nat) : Nat → SearchQuery → Nat
  | 0,_ => 0
  | n+1,q =>
    let result := advance q
    match result.1 with
    | some _ => charge q
    | none => charge q + result.2.1.elim 0 (transitionCharges charge n)
        + result.2.2.elim 0 (transitionCharges charge n)

theorem charged_tree_bound (charge : SearchQuery → Nat) {root : SearchQuery} {cap : Nat}
    (uniform : ∀ q, Reaches root q → charge q ≤ cap) (fuel : Nat) {q : SearchQuery} (reached : Reaches root q) :
    transitionCharges charge fuel q ≤ cap*(runSearch fuel q).2 := by
  induction fuel generalizing q with
  | zero => simp [runSearch,transitionCharges]
  | succ fuel ih =>
    let o := advance q
    have base := uniform q reached
    cases answer : o.1 with
    | some b =>
      simpa only [transitionCharges,runSearch,← show o = advance q from rfl,answer,Nat.mul_one] using base
    | none =>
      have slot (child : Option SearchQuery) (atRoot : ∀ p, child = some p → Reaches root p) :
          child.elim 0 (transitionCharges charge fuel) ≤ cap*(child.elim (false,0) (runSearch fuel)).2 := by
        cases child with
        | none => simp
        | some p => exact ih (atRoot p rfl)
      have left := slot o.2.1 (fun _ h => .left reached h)
      have right := slot o.2.2 (fun _ h => .head reached h)
      simp only [transitionCharges,runSearch,← show o = advance q from rfl,answer]
      change charge q+o.2.1.elim 0 (transitionCharges charge fuel)+o.2.2.elim 0 (transitionCharges charge fuel) ≤
        cap*(1+(o.2.1.elim (false,0) (runSearch fuel)).2+(o.2.2.elim (false,0) (runSearch fuel)).2)
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add (Nat.add_le_add base left) right

private abbrev N := encNat
private abbrev Es := encList (encPair N N)
private abbrev Q := encPair Es N
private abbrev O := encOption Q
private abbrev S := encPair (encOption encBool) (encPair O O)

theorem certified_transition_budget :
    ∃ t s : Nat → Nat, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
      ComputableInTimeAndSpaceOfLength advance Q S t s ∧
      ∃ c d : Nat, ∀ q : SearchQuery,
        transitionCharges (fun r => t ((Q r).length)) (slack q+1) q ≤
          c*(inputBitEnvelope ((Q q).length)+1)^d * Nat.fib (slack q+3) := by
  obtain ⟨t,s,time,space,machine⟩ := advance_poly
  obtain ⟨c,d,bound⟩ := polynomiallyBounded_iff_le.mp time
  refine ⟨t,s,time,space,machine,c,d,fun q => ?_⟩
  let cap := c*(inputBitEnvelope ((Q q).length)+1)^d
  have uniform (r : SearchQuery) (reached : Reaches q r) : t ((Q r).length) ≤ cap :=
    (bound _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (reachable_bit_length reached) 1) _))
  have measured := charged_tree_bound (fun child => t ((Q child).length)) uniform (slack q+1) Reaches.start
  have count := (run_search_exact_bound (slack q+1) q (by omega)).2
  exact measured.trans (Nat.mul_le_mul_left _ (by omega))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
