import ResidualAffineObservationRankPrivateGroupReadings

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Readings

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Query Satisfiable)
open PrivateGroupProjection (Problem HasBlock obstruction obstruction_sat_exact)
open PrivateGroupMass (locked locked_exact directions bill remainder mem_remainder dropGroup)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 2300000
set_option maxRecDepth 15500

def onSignals (groupCap k cap : Nat) (q : Query) : Option Bool :=
  (AffineClauseVolume.solve q).orElse fun _ => PrivateGroupProjection.solve groupCap k cap q

theorem onSignals_exact {groupCap k cap : Nat} {q : Query} {b : Bool} (hit : onSignals groupCap k cap q = some b) :
    b = true ↔ Satisfiable q := by
  cases first : AffineClauseVolume.solve q with
  | none => exact PrivateGroupProjection.solve_exact (by simpa [onSignals,first] using hit)
  | some a =>
    have eq : a = b := by simpa [onSignals,first] using hit
    subst b
    exact AffineClauseVolume.solve_exact first

def decideBlock (groupCap k cap : Nat) (p : Problem) : Option Bool :=
  (PrivateGroupProjection.decideBlock p).orElse fun _ => onSignals groupCap k cap (compile p)

theorem decideBlock_exact {groupCap k cap : Nat} {p : Problem} {b : Bool}
    (hit : decideBlock groupCap k cap p = some b) :
    b = true ↔ HasBlock p := by
  cases first : PrivateGroupProjection.decideBlock p with
  | none => exact (onSignals_exact (by simpa [decideBlock,first] using hit)).trans (compile_exact p)
  | some a =>
    have eq : a = b := by simpa [decideBlock,first] using hit
    subst b
    exact PrivateGroupProjection.decideBlock_exact first

theorem decideBlock_retains {groupCap k cap : Nat} {p : Problem} {b : Bool}
    (old : PrivateGroupProjection.decideBlock p = some b) :
    decideBlock groupCap k cap p = some b := by simp [decideBlock,old]

def matching (width groupCap k cap : Nat) (q : Query) (g : CNF Nat) : Bool :=
  let outside := (remainder q.2 g).distinctVars
  (bill width (directions q.1 outside) g == 2^width) &&
    (decideBlock groupCap k cap (obstruction q.1 outside g) == some false)

def eligible (width groupCap k cap : Nat) (q : Query) (g : CNF Nat) : Bool :=
  (g.all fun c => decide (c.length ≤ width)) && matching width groupCap k cap q g

theorem eligible_lifts {width groupCap k cap : Nat} {q : Query} {g : CNF Nat}
    (hit : eligible width groupCap k cap q g = true) {a : Assignment} (base : q.1.Holds a) :
    Satisfiable (locked q.1 (remainder q.2 g).distinctVars a,g) := by
  obtain ⟨widths,accepted⟩ := Bool.and_eq_true_iff.mp hit
  have small (c : Clause Nat) (hc : c ∈ g) : c.length ≤ width :=
    of_decide_eq_true (List.all_eq_true.mp widths c hc)
  obtain ⟨tight,notBlocked⟩ := Bool.and_eq_true_iff.mp accepted
  have eq : bill width (directions q.1 (remainder q.2 g).distinctVars) g = 2^width :=
    beq_iff_eq.mp tight
  have no : ¬ HasBlock (obstruction q.1 (remainder q.2 g).distinctVars g) :=
    fun block => Bool.false_ne_true ((decideBlock_exact (beq_iff_eq.mp notBlocked)).mpr block)
  by_contra empty
  exact no ((obstruction_sat_exact small eq).mpr ⟨a,base,empty⟩)

theorem eligible_exact {width groupCap k cap : Nat} {q : Query} {g : CNF Nat}
    (hit : eligible width groupCap k cap q g = true) :
    Satisfiable (dropGroup q g) ↔ Satisfiable q := by
  constructor
  · rintro ⟨a,ha,old⟩
    obtain ⟨b,hb,group⟩ := eligible_lifts hit ha
    obtain ⟨base,same⟩ := (locked_exact ..).mp hb
    refine ⟨b,base,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    by_cases belongs : c ∈ g
    · exact (CNF.eval_eq_true_iff ..).mp group c belongs
    · have inside := mem_remainder.mpr ⟨hc,belongs⟩
      have sameClause : c.eval b = c.eval a := Clause.eval_congr fun l hl =>
        same l.1 (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,inside,l.2,hl⟩))
      exact sameClause.trans ((CNF.eval_eq_true_iff ..).mp old _ inside)
  · rintro ⟨a,ha,body⟩
    exact ⟨a,ha,(CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp body c (mem_remainder.mp hc).1⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Readings

