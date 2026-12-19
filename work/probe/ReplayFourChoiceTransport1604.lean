import ResidualFourChoiceTransportQuotient
import ReplayFourChoiceRecoding1603

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Transport.Tests

open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Tests

def twistedWithBan : Edges 3 := fun i j a b =>
  if i = 0 ∧ j = 0 then !(a == (false,false) && b == (false,false))
  else twistedTriangle i j a b

def exposedDomains {n : Nat} (edges : Edges n) : List (Nat × List Choice) :=
  let q := discover edges
  ((List.finRange n).filter fun r => !(members q r).isEmpty).map fun r =>
    (r.val,domainValues edges q r)

def twoCycles (deny : Bool) : Edges 4 := fun i j a b =>
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 3) then b == a
  else if (i.val = 1 ∧ j.val = 0) ∨ (i.val = 3 ∧ j.val = 2) then b == (a.2,a.1)
  else if i.val = 0 ∧ j.val = 2 then
    if deny then !(a.1 == a.2 && b.1 == b.2) else a.1 == b.1
  else true

theorem banned_cycle_unsat : ¬ ∃ w, original twistedWithBan w := by
  rintro ⟨w,valid⟩
  have step01 : w 1 = w 0 := by
    have h := valid 0 1
    change (w 1 == w 0) = true at h
    exact beq_iff_eq.mp h
  have step12 : w 2 = w 1 := by
    have h := valid 1 2
    change (w 2 == w 1) = true at h
    exact beq_iff_eq.mp h
  have last : w 0 = ((w 2).2,(w 2).1 ^^ (w 2).2) := by
    have h := valid 2 0
    change (w 0 == ((w 2).2,(w 2).1 ^^ (w 2).2)) = true at h
    exact beq_iff_eq.mp h
  have fixed (a : Choice) : a = (a.2,a.1 ^^ a.2) → a = (false,false) := by
    rcases a with ⟨a,b⟩
    cases a <;> cases b <;> decide
  have only := fixed (w 0) (by simpa only [step12,step01] using last)
  have reject := valid 0 0
  change (!(w 0 == (false,false) && w 0 == (false,false))) = true at reject
  simp [only] at reject

theorem banned_split_unsat : ¬ (splitWithEdges twistedWithBan).Satisfiable :=
  banned_cycle_unsat ∘ (splitWithEdges_exact _).mp

theorem original_twisted_undecided : solveRecoded twistedTriangle = none :=
  twisted_declines

theorem twisted_domains : exposedDomains twistedTriangle = [(0,[(false,false)])] := by decide +kernel

theorem banned_domains : exposedDomains twistedWithBan = [(0,[])] := by decide +kernel

theorem two_cycle_domains_match :
    exposedDomains (twoCycles false) = [(0,[(false,false),(true,true)]),(2,[(false,false),(true,true)])] ∧
    exposedDomains (twoCycles true) = [(0,[(false,false),(true,true)]),(2,[(false,false),(true,true)])] := by
  decide +kernel

theorem twisted_decided : reduceFirst twistedTriangle = some true := by
  have pass : smallProfiles (prepareQuotient twistedTriangle (discover twistedTriangle)).1 = true := by decide +kernel
  have has := reduceFirst_total_small ((smallProfiles_exact _ _).mp pass)
  cases h : reduceFirst twistedTriangle with
  | none => simp [h] at has
  | some b => exact congrArg some ((reduceFirst_exact h).mpr twisted_has_model)

theorem banned_decided : reduceFirst twistedWithBan = some false := by
  have pass : smallProfiles (prepareQuotient twistedWithBan (discover twistedWithBan)).1 = true := by decide +kernel
  have has := reduceFirst_total_small ((smallProfiles_exact _ _).mp pass)
  cases h : reduceFirst twistedWithBan with
  | none => simp [h] at has
  | some b =>
      exact congrArg some (Bool.eq_false_of_not_eq_true (banned_cycle_unsat ∘ (reduceFirst_exact h).mp))

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Transport.Tests

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Transport

#print axioms permutations_count
#print axioms permutations_complete
#print axioms fixed_support_bound
#print axioms matches_exact
#print axioms findPermutation_as_search
#print axioms stored_pair_count
#print axioms findPermutation_sound
#print axioms findPermutation_complete
#print axioms evaluate_materialize
#print axioms lift_start
#print axioms merge_exact_lift
#print axioms scanEdge_keeps
#print axioms discover_keeps
#print axioms edgePositions_count
#print axioms liveRoots_mem
#print axioms merge_root
#print axioms merge_roots
#print axioms merge_roots_decrease
#print axioms merge_preserves_equal
#print axioms scan_preserves_equal
#print axioms scan_unifies
#print axioms discover_unifies
#print axioms mem_members
#print axioms domain_mem
#print axioms smallProfiles_exact
#print axioms emptyProfiles_exact
#print axioms quotient_get
#print axioms quotient_lifts
#print axioms members_total
#print axioms members_pairs
#print axioms tableProbes_bound
#print axioms normalize_lift
#print axioms quotient_accepts_lift
#print axioms quotient_exact
#print axioms cycle_fixed
#print axioms cycle_restricts_domain
#print axioms quotient_recodes_small
#print axioms reduceFirst_exact
#print axioms reduceFirst_total_small
#print axioms reduceFirst_split_exact
#print axioms Tests.banned_cycle_unsat
#print axioms Tests.banned_split_unsat
#print axioms Tests.original_twisted_undecided
#print axioms Tests.twisted_domains
#print axioms Tests.banned_domains
#print axioms Tests.two_cycle_domains_match
#print axioms Tests.twisted_decided
#print axioms Tests.banned_decided

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Transport

