import ResidualAffineObservationRankSharedState

/-! The recursion bound includes children of rank zero and skipped fallback leaves. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open AffineClauseVolume (Query)

set_option maxHeartbeats 2200000
set_option maxRecDepth 14500

theorem choose_none_of_rank_zero {k : Nat} {q : Query} (zero : observationRank q = 0) :
    choose k q = none := by
  cases found : choose k q with
  | none => rfl
  | some plan =>
    have decrease := (choose_sound found).2.2.2.2
    simp only [zero,zero_pow (Nat.succ_ne_zero k),Nat.not_lt_zero] at decrease

def fullVisits (k cap : Nat) : Nat → Query → Nat
  | 0,_ => 1
  | fuel+1,q =>
    if (Conditioned.solve k cap q).isSome then 1 else
      match choose k q with
      | none => 1
      | some plan => 1 + ((keys plan.2).map (fullVisits k cap fuel)).sum

def fanoutBudget (k names : Nat) : Nat := 2^k * (names+1)

theorem reachable_fanout {k : Nat} {root q : Query} {plan : Plan}
    (path : Reachable k root q) (hit : choose k q = some plan) :
    (keys plan.2).length ≤ fanoutBudget k root.2.distinctVars.length := by
  have names := (CNF.nodup_distinctVars q.2).length_le_of_subset (reachable_cnf_scope path)
  exact (chosen_child_count hit).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right names 1))

private theorem sum_budget {α : Type} (items : List α) (credit : Nat) (f g : α → Nat)
    (bounded : ∀ q ∈ items, f q ≤ credit * g q + 1) :
    (items.map f).sum ≤ credit * (items.map g).sum + items.length := by
  induction items with
  | nil => simp
  | cons p ps ih =>
    have head := bounded p List.mem_cons_self
    have tail := ih (fun v hv => bounded v (List.mem_cons_of_mem p hv))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add]
    omega

private def rankZero (q : Query) : Nat := if observationRank q = 0 then 1 else 0

theorem fullVisits_charge {k cap fuel : Nat} {root q : Query} (path : Reachable k root q) :
    fullVisits k cap fuel q ≤ (fanoutBudget k root.2.distinctVars.length + 1) * visits k cap fuel q +
      rankZero q := by
  let c := fanoutBudget k root.2.distinctVars.length
  change fullVisits k cap fuel q ≤ (c+1) * visits k cap fuel q + rankZero q
  have atMostOne (p : Query) : rankZero p ≤ 1 := by unfold rankZero; split <;> omega
  induction fuel generalizing q with
  | zero =>
    by_cases h : 0 < observationRank q
    · have nonzero : observationRank q ≠ 0 := Nat.ne_of_gt h
      simp [fullVisits,visits,h,rankZero,nonzero]
    · have zero : observationRank q = 0 := by omega
      simp [fullVisits,visits,zero,rankZero]
  | succ n ih =>
    by_cases positive : 0 < observationRank q
    · have nonzero : observationRank q ≠ 0 := Nat.ne_of_gt positive
      cases base : Conditioned.solve k cap q with
      | some b => simp [fullVisits,visits,base,positive,rankZero,nonzero]
      | none =>
        cases selected : choose k q with
        | none => simp [fullVisits,visits,base,selected,positive,rankZero,nonzero]
        | some plan =>
          have capacity : (keys plan.2).length ≤ c := reachable_fanout path selected
          have together := sum_budget (keys plan.2) (c+1) (fullVisits k cap n) (visits k cap n)
            (fun p used => (ih (Reachable.child path selected used)).trans
              (Nat.add_le_add_left (atMostOne p) _))
          simp only [fullVisits,visits,base,Option.isSome_none,Bool.false_eq_true,ite_false,
            ite_eq_left positive,selected,rankZero,ite_eq_right nonzero,Nat.add_zero]
          rw [Nat.mul_add,Nat.mul_one]
          omega
    · have zero : observationRank q = 0 := by omega
      have no := choose_none_of_rank_zero (k := k) zero
      cases base : Conditioned.solve k cap q <;>
        simp [fullVisits,visits,base,zero,no,rankZero]

theorem fullVisits_bound (k cap fuel : Nat) (q : Query) :
    fullVisits k cap fuel q ≤
      (fanoutBudget k q.2.distinctVars.length + 1) * observationRank q ^ (k+1) + 1 := by
  have cost := fullVisits_charge (k := k) (cap := cap) (fuel := fuel) (Reachable.initial (root := q))
  have rem : rankZero q ≤ 1 := by unfold rankZero; split <;> omega
  exact cost.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (visits_bound k cap fuel q)) rem)

def fullCallBudget (k bits : Nat) : Nat := (fanoutBudget k bits + 1) * bits^(k+1) + 1

theorem fullVisits_encoded_bound (k cap fuel : Nat) (q : Query) :
    fullVisits k cap fuel q ≤ fullCallBudget k (encQuery q).length := by
  have names : q.2.distinctVars.length ≤ (encQuery q).length := by
    rw [CNF.length_distinctVars]
    exact (q.2.numVars_le_length_vars.trans (SAT.length_vars_le q.2)).trans
      (length_le_encPair_right AffineRows.encSystem encCNF q)
  have rank := (rank_le_vars q).trans names
  have fan : fanoutBudget k q.2.distinctVars.length ≤ fanoutBudget k (encQuery q).length :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right names 1)
  exact (fullVisits_bound k cap fuel q).trans
    (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right fan 1) (Nat.pow_le_pow_left rank _)) 1)

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared