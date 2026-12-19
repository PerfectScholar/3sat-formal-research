import ResidualAffineObservationRankAbsorption

/-! Finite replay certificates use small affine subboards without evaluating
the whole saturation in the kernel. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Query)
open AffineRows (Eqn Equations)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 2000000
set_option maxRecDepth 12500

structure Job where
  localBoard : Equations
  clause : Clause Nat
  learned : Eqn

def permitted (q : Query) (known : Equations) (job : Job) : Bool :=
  (q.2.contains job.clause && job.localBoard.all (fun e => (q.1 ++ known).contains e)) &&
    (RankOneClosure.inspect (job.localBoard,job.clause) == some job.learned)

def validate (q : Query) : Equations → List Job → Bool
  | _,[] => true
  | known,j::rest => permitted q known j && validate q (j.learned :: known) rest

def certifies (q : Query) (trace : List Job) : Bool :=
  validate q [] trace && q.2.all (fun c => (trace.map Job.clause).contains c)

private theorem permitted_support {q : Query} {known : Equations} {j : Job}
    (hit : permitted q known j = true) :
    j.clause ∈ q.2 ∧ j.localBoard ⊆ q.1 ++ known ∧
      RankOneClosure.inspect (j.localBoard,j.clause) = some j.learned := by
  simp only [permitted,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,beq_iff_eq] at hit
  exact ⟨hit.1.1,hit.1.2,hit.2⟩

theorem validate_sound {q : Query} {known : Equations} {trace : List Job}
    (start : RankOneClosure.Entails (RankOneClosure.close q).1 known)
    (ok : validate q known trace = true) :
    ∀ j ∈ trace, ∀ a : Assignment, (RankOneClosure.close q).1.Holds a → j.clause.eval a = true := by
  induction trace generalizing known with
  | nil => simp
  | cons job rest ih =>
    have ⟨admitted,remaining⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨original,sub,exactRow⟩ := permitted_support admitted
    have stable := RankOneClosure.close_stable q
    have ambient : RankOneClosure.Entails (RankOneClosure.close q).1 job.localBoard := by
      intro a ha e he
      rcases List.mem_append.mp (sub he) with old | before
      · exact stable.1 a ha e old
      · exact start a ha e before
    have localRep : RankOneClosure.Local (RankOneClosure.close q).1 job.clause :=
      ⟨job.learned,fun a ha => RankOneClosure.inspect_exact exactRow (ambient a ha)⟩
    have verifies := stable.2 job.clause original localRep
    have learned : RankOneClosure.Entails (RankOneClosure.close q).1 (job.learned :: known) := by
      intro a ha e he
      rcases List.mem_cons.mp he with rfl | earlier
      · exact (RankOneClosure.inspect_exact exactRow (ambient a ha)).mpr (verifies a ha)
      · exact start a ha e earlier
    intro j listed a ha
    rcases List.mem_cons.mp listed with rfl | after
    · exact verifies a ha
    · exact ih learned remaining j after a ha

/-- A checked trace covering the original clauses certifies that actual saturation leaves no ordinary rows. -/
theorem certifies_empty {q : Query} {trace : List Job} (ok : certifies q trace = true) :
    (RankOneClosure.close q).2 = [] := by
  obtain ⟨traceOK,coverage⟩ := Bool.and_eq_true_iff.mp ok
  have yes := validate_sound (known := []) (fun _ _ _ gone => (List.not_mem_nil gone).elim) traceOK
  have sub := (RankOneClosure.iterate_scope q q.2.length).2.1
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c used
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp coverage c (sub.subset used))
  obtain ⟨job,hjob,rfl⟩ := List.mem_map.mp listed
  have no := (RankOneClosure.no_change_iff _).mp (RankOneClosure.close_fixed q) _ used
  have rep : RankOneClosure.Local (RankOneClosure.close q).1 job.clause :=
    ⟨⟨[],false⟩,fun a ha => by simp [AffineEquation.Holds,Bool.zero_eq_false,yes job hjob a ha]⟩
  have contradiction := RankOneClosure.inspect_complete rep
  rw [no] at contradiction
  cases contradiction

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed