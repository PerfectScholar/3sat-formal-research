import ResidualAffineCoverTwoCutsLearningIsolation

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn)
open AffineCoverLeaf (Query)

set_option maxRecDepth 15100
set_option maxHeartbeats 500000

private theorem scan_none {q : Query} (model : AffineCoverLeaf.SAT q)
    (blocks : ∀ e ∈ directions q,∀ f ∈ directions q,probe q e f ≠ some true) : scan q = none := by
  cases result : scan q with
  | none => rfl
  | some bit =>
    cases bit with
    | false =>
      exact ((by decide : false ≠ true) ((scan_correct q false result).mpr model)).elim
    | true =>
      obtain ⟨e,he,found⟩ := List.exists_of_findSome?_eq_some result
      obtain ⟨f,hf,hit⟩ := List.exists_of_findSome?_eq_some found
      exact (blocks e he f hf hit).elim

theorem every_old_pair_abstains : AffineCoverTwoCuts.scan (fixture false) = none :=
  scan_none full_query_has_a_model fun _ he _ hf => single_pair_cannot_return_a_model he hf

private theorem fallback_of_empty_scan {q : Query} (pending : q.2.isEmpty = false)
    (scanned : scan q = none) : AffineCoverTwoCuts.fallback q = none := by
  simpa only [AffineCoverTwoCuts.fallback,AffineCoverPairClosure.finish,pending,Bool.false_eq_true,ite_false]
    using scanned

private theorem fallback_none : AffineCoverTwoCuts.fallback (fixture false) = none := by
  have pending : (fixture false).2.isEmpty = false := by decide +kernel
  exact fallback_of_empty_scan pending every_old_pair_abstains

private theorem old_of_fixed {q : Query} (fixed : AffineCoverGrouped.Saturation.close q = q)
    (abstains : AffineCoverTwoCuts.fallback q = none) : AffineCoverTwoCuts.run q = none := by
  rw [AffineCoverTwoCuts.run,fixed]
  exact abstains

theorem prior_run_abstains : AffineCoverTwoCuts.run (fixture false) = none :=
  old_of_fixed fixture_fixed fallback_none

private theorem new_of_fixed {q : Query} (fixed : AffineCoverGrouped.Saturation.close q = q)
    (abstains : AffineCoverTwoCuts.fallback q = none) (found : runLearned q = some true) :
    run q = some true := by
  rw [run,fixed,continueWith,abstains]
  exact found

theorem shared_learning_answers_product : run (fixture false) = some true :=
  new_of_fixed fixture_fixed fallback_none three_certificates_suffice

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Controls

