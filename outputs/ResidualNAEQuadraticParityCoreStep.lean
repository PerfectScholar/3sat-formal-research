import ResidualNAEQuadraticParityCore
import ResidualNAEQuadraticTriangleClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore

open Cslib.Logic.PL Cslib.Complexity
open Budget (OptionFeasible floor defect preferred rank rounds mass)
open Iteration (Feasible fuel)
open Alternating (potential)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
  (Pins equations pins_hold)

set_option maxHeartbeats 1950000

def account (e : Energy) : Account := assess (initial e.2)

def remainingSlack (e : Energy) (s : Account) : Int := e.1-floor e.2-s.1

def pinsAt (s : Int) (rows : Capacities) : Pins :=
  (rows.filter (fun r => decide (s < (r.2 : Int)))).map Prod.fst

def pins (e : Energy) : Pins :=
  let s := account e
  pinsAt (remainingSlack e s) s.2

def step (e : Energy) : Option Energy :=
  let s := account e
  let gap := remainingSlack e s
  if gap < 0 then none
  else
    let ps := pinsAt gap s.2
    if ps.isEmpty then some e
    else if XORSAT.solve (equations ps) then some (Budget.contract e ps) else none

theorem start_cost (a : Nat → Bool) (es : List Coupling) :
    cost (badPin a) (initial es) = (es.map (defect a)).sum := by
  induction es with
  | nil => rfl
  | cons r es ih =>
    by_cases loop : r.1.1 = r.1.2
    · have skip : initial (r::es) = initial es := by simp [initial,loop]
      rw [skip,ih]
      simp [defect,loop]
    · let q : Capacity := ((r.1,preferred r),2*r.2.natAbs)
      have filter : (r::es).filter (fun w : Coupling => w.1.1 != w.1.2) =
          r::es.filter (fun w : Coupling => w.1.1 != w.1.2) := by simp [loop]
      by_cases zero : r.2 = 0
      · have off : positive q = false := by simp [positive,q,zero]
        have skip : initial (r::es) = initial es := by
          simp only [initial,filter,List.map_cons,List.filter_cons,show ((r.1,preferred r),2*r.2.natAbs) = q from rfl,
            off,Bool.false_eq_true,ite_false]
        rw [skip,ih]
        simp [defect,zero]
      · have on : positive q = true := by simp [positive,q,zero]
        have keep : initial (r::es) = q::initial es := by
          simp only [initial,filter,List.map_cons,List.filter_cons,
            show ((r.1,preferred r),2*r.2.natAbs) = q from rfl,on,ite_true]
        rw [keep]
        change (if badPin a q.1 then q.2 else 0) + cost (badPin a) (initial es) =
          defect a r + (es.map (defect a)).sum
        rw [ih]
        by_cases eq : edgeBit a r.1 = preferred r <;> simp [q,badPin,defect,loop,eq]

theorem starting_source {es : List Coupling} {p : Pin} (h : p ∈ (initial es).map Prod.fst) :
    ∃ r ∈ es, r.1.1 ≠ r.1.2 ∧ p = (r.1,preferred r) := by
  obtain ⟨r,used,eq⟩ := List.mem_map.mp h
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
  obtain ⟨inside,off⟩ := List.mem_filter.mp hs
  exact ⟨s,inside,bne_iff_ne.mp off,eq.symm⟩

theorem account_source (e : Energy) : (account e).2.map Prod.fst ⊆ (initial e.2).map Prod.fst := by
  have loop (i : Nat) : (tick^[i] (0,initial e.2)).2.map Prod.fst ⊆ (initial e.2).map Prod.fst := by
    induction i with
    | zero => exact List.Subset.refl _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ hr => ih (tick_pins_subset _ hr)
  exact loop (initial e.2).length

theorem account_bound (a : Nat → Bool) (e : Energy) :
    (account e).1 + cost (badPin a) (account e).2 ≤ (e.2.map (defect a)).sum := by
  rw [← start_cost]
  exact assess_bound a (initial e.2)

private theorem account_incurred {rows : Capacities} {r : Capacity} {a : Nat → Bool}
    (h : r ∈ rows) (bad : badPin a r.1 = true) : r.2 ≤ cost (badPin a) rows := by
  induction rows with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · simp [cost,bad]
    · exact (ih tail).trans (Nat.le_add_left ..)

theorem pins_source {e : Energy} {p : Pin} (h : p ∈ pins e) :
    ∃ r ∈ (account e).2, remainingSlack e (account e) < (r.2 : Int) ∧
      r.1 = p := by
  obtain ⟨r,used,eq⟩ := List.mem_map.mp h
  obtain ⟨hr,tight⟩ := List.mem_filter.mp used
  exact ⟨r,hr,of_decide_eq_true tight,eq⟩

theorem pins_fit {e : Energy} {a : Nat → Bool} (h : energyCost a e.2 ≤ (e.1 : ℚ)) :
    (equations (pins e)).Holds a := by
  apply (pins_hold _ _).mpr
  intro p hp
  obtain ⟨r,used,tight,rfl⟩ := pins_source hp
  by_contra contrary
  have charge := account_incurred used (bne_iff_ne.mpr contrary)
  have bound := account_bound a e
  rw [← Iteration.evalInteger_exact] at h
  have yes : Iteration.evalInteger e.2 a ≤ e.1 := by exact_mod_cast h
  rw [Budget.score_decomposition] at yes
  unfold remainingSlack at tight
  omega

theorem infeasible_of_remaining {e : Energy} (low : remainingSlack e (account e) < 0) : ¬ Feasible e := by
  rintro ⟨a,ha⟩
  have bound := account_bound a e
  rw [← Iteration.evalInteger_exact] at ha
  have yes : Iteration.evalInteger e.2 a ≤ e.1 := by exact_mod_cast ha
  rw [Budget.score_decomposition] at yes
  unfold remainingSlack at low
  omega

private theorem variables_shrink {e : Energy} (nonempty : pins e ≠ []) :
    fuel (Budget.contract e (pins e)) < fuel e := by
  obtain ⟨p,ps,eq⟩ := List.exists_cons_of_ne_nil nonempty
  have hp : p ∈ pins e := by rw [eq]; exact List.mem_cons_self
  obtain ⟨r,used,_,rfl⟩ := pins_source hp
  obtain ⟨x,hx,off,shape⟩ := starting_source (account_source e (List.mem_map_of_mem used))
  rw [shape] at hp
  exact Budget.contract_strict_of_edge hp hx off

private theorem inconsistent_rejects {e : Energy} (h : XORSAT.solve (equations (pins e)) = false) : ¬ Feasible e := by
  rintro ⟨a,ha⟩
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,pins_fit ha⟩
  rw [h] at yes
  contradiction

private theorem step_form (e : Energy) :
    step e = if remainingSlack e (account e) < 0 then none
      else if (pins e).isEmpty then some e
      else if XORSAT.solve (equations (pins e)) then some (Budget.contract e (pins e)) else none := rfl

theorem step_exact (e : Energy) : OptionFeasible (step e) ↔ Feasible e := by
  rw [step_form]
  by_cases low : remainingSlack e (account e) < 0
  · simpa only [ite_eq_left low,OptionFeasible,false_iff] using infeasible_of_remaining low
  · cases empty : (pins e).isEmpty
    · cases ready : XORSAT.solve (equations (pins e))
      · simpa only [ite_eq_right low,empty,Bool.false_eq_true,ite_false,ready,OptionFeasible,false_iff]
          using inconsistent_rejects ready
      · simpa only [ite_eq_right low,empty,Bool.false_eq_true,ite_false,ready,ite_true,OptionFeasible]
          using (Budget.contract_exact_of_fit (fun _ h => pins_fit h))
    · simp [low,OptionFeasible]

theorem step_progress (e : Energy) : step e = some e ∨ rank (step e) < rank (some e) := by
  rw [step_form]
  by_cases low : remainingSlack e (account e) < 0
  · right
    simp [low,rank,rounds]
  · cases empty : (pins e).isEmpty
    · cases ready : XORSAT.solve (equations (pins e))
      · right
        simp [low,rank,rounds]
      · have nonempty : pins e ≠ [] := by intro h; simp [h] at empty
        right
        simpa [low,empty,ready,rank,rounds] using variables_shrink nonempty
    · left
      simp [low]

theorem step_resources {e r : Energy} (h : step e = some r) :
    potential r ≤ potential e ∧ mass r ≤ mass e ∧ liveNames r.2 ⊆ liveNames e.2 := by
  rw [step_form] at h
  by_cases low : remainingSlack e (account e) < 0
  · simp [low] at h
  · cases empty : (pins e).isEmpty
    · cases ready : XORSAT.solve (equations (pins e))
      · simp [low,empty,ready] at h
      · have same : Budget.contract e (pins e) = r := by simpa [low,empty,ready] using h
        subst r
        have names : liveNames (Budget.contract e (pins e)).2 ⊆ liveNames e.2 :=
          fun _ hv => (Budget.contract_names hv).1
        have rows : (Budget.contract e (pins e)).2.length ≤ e.2.length := Budget.transport_count ..
        have count := Alternating.fuel_le names
        refine ⟨?_,Budget.transport_mass ..,names⟩
        unfold potential
        omega
    · have same : e = r := by simpa [low,empty] using h
      subst r
      exact ⟨le_rfl,le_rfl,List.Subset.refl _⟩

#print axioms account_bound
#print axioms pins_fit
#print axioms step_exact
#print axioms step_progress

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore
