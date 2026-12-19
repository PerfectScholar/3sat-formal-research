import ResidualNAEQuadraticCliqueDensePairsSoftBudget
import ResidualNAEQuadraticCliqueDensePairsSoftCharges

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock

open Cslib.Logic.PL Cslib.Complexity
open ParityCore (Capacities Account)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations)

set_option maxHeartbeats 1400000

private theorem pad_clean (e : Energy) : Fixed.Canonical (pad e).2 := Fixed.normalize_canonical _

attribute [local irreducible] pad

private def limit (e : Energy) : Nat := 2*(strength (Budget.normalize e).2).natAbs

def AboveFloor (e : Energy) : Prop :=
  -((Budget.edgeMass (Budget.normalize e).2 : Nat) : Int) ≤ (Budget.normalize e).1

private def Within (cs : Capacities) (bound : Nat) : Prop := ∀ r ∈ cs, r.2 ≤ bound

private def capacity (r : Coupling) : ParityCore.Capacity := ((r.1,Budget.preferred r),2*r.2.natAbs)

private theorem initial_eq {xs : List Coupling} (clean : Fixed.Canonical xs) :
    ParityCore.initial xs = xs.map capacity := by
  have all := List.filter_eq_self.mpr (fun r h => bne_iff_ne.mpr (clean.2 r h).1.ne)
  unfold ParityCore.initial
  rw [all]
  apply List.filter_eq_self.mpr
  intro r used
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
  simp [ParityCore.positive,(clean.2 s hs).2]

private theorem capacity_bound (e : Energy) : Within (ParityCore.initial (pad e).2) (limit e) := by
  rw [initial_eq (pad_clean e)]
  intro r used
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
  have nonneg := (magnitude_positive (Budget.normalize e).2).le
  have weight := every_edge_bound e hs
  change 2*s.2.natAbs ≤ 2*(strength (Budget.normalize e).2).natAbs
  have h : 0 ≤ strength (Budget.normalize e).2 := by unfold strength; positivity
  have weight' : s.2.natAbs ≤ (strength (Budget.normalize e).2).natAbs := by
    exact_mod_cast (weight.trans_eq (Int.natAbs_of_nonneg h).symm)
  omega

private theorem initial_simple {xs : List Coupling} (clean : Fixed.Canonical xs) :
    SimplePins ((ParityCore.initial xs).map Prod.fst) := by
  rw [initial_eq clean]
  refine ⟨?_,?_⟩
  · simpa only [List.map_map,Function.comp_def,capacity] using clean.1
  · intro p used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact (clean.2 s hs).1

private theorem initial_mass {xs : List Coupling} (clean : Fixed.Canonical xs) :
    capacityMass (ParityCore.initial xs) = 2 * Budget.edgeMass xs := by
  rw [initial_eq clean]
  simp only [capacityMass,List.map_map,Function.comp_def,capacity,Budget.edgeMass]
  clear clean
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem reduce_within {cs : Capacities} {bound : Nat} (h : Within cs bound)
    (ps : List ParityCore.Pin) (pay : Nat) : Within (ParityCore.reduce cs ps pay) bound := by
  intro r used
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
  have lower : (ParityCore.debit ps pay s).2 ≤ s.2 := by
    unfold ParityCore.debit
    split <;> omega
  exact lower.trans (h s hs)

private theorem tick_within {s : Account} {bound : Nat} (h : Within s.2 bound) :
    Within (ParityCore.tick s).2 bound := by
  cases hit : XORSAT.solve (equations (s.2.map Prod.fst))
  · simpa only [ParityCore.tick,hit,Bool.false_eq_true,ite_false] using
      (reduce_within h (ParityCore.core (s.2.map Prod.fst)) (ParityCore.pay s.2 (ParityCore.core (s.2.map Prod.fst))))
  · simpa only [ParityCore.tick,hit,ite_true] using h

private theorem recorded_limits {cs : Capacities} {bound : Nat} (h : Within cs bound) :
    Within (PaidCore.record cs).1.2 bound ∧ ∀ t ∈ (PaidCore.record cs).2, t.1 ≤ bound := by
  let base : PaidCore.Recorded := ((0,cs),[])
  have loop (i : Nat) : let s := PaidCore.next^[i] base
      Within s.1.2 bound ∧ ∀ t ∈ s.2, t.1 ≤ bound := by
    induction i with
    | zero => exact ⟨h,by simp [base]⟩
    | succ i ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply']
      let s := PaidCore.next^[i] base
      change Within (PaidCore.next s).1.2 bound ∧ ∀ t ∈ (PaidCore.next s).2, t.1 ≤ bound
      refine ⟨by rw [PaidCore.next_account]; exact tick_within ih.1,?_⟩
      cases q : PaidCore.quote s.1.2 with
      | none =>
        rw [PaidCore.next,q]
        exact ih.2
      | some ticket =>
        rw [PaidCore.next,q]
        intro t used
        rcases List.mem_cons.mp used with rfl | tail
        · obtain ⟨core,price,unsat⟩ := PaidCore.quote_data q
          have sub : t.2 ⊆ s.1.2.map Prod.fst := core.symm ▸ ParityCore.core_subset _
          obtain ⟨r,hr,_,eq⟩ := (ParityCore.selected_min sub unsat).1
          rw [price,← eq]
          exact ih.1 r hr
        · exact ih.2 t tail
  exact loop cs.length

private theorem slack_large (e : Energy) (floor : AboveFloor e) :
    (limit e : Int) ≤ ParityCore.remainingSlack (pad e) (ParityCore.account (pad e)) := by
  have clean := pad_clean e
  have budget := assess_three _ (initial_simple clean)
  rw [initial_mass clean] at budget
  have large := gap_after_third e floor (charge := (ParityCore.account (pad e)).1) (by
    unfold ParityCore.account
    omega)
  have pos : 0 ≤ strength (Budget.normalize e).2 := by
    have h := magnitude_positive (Budget.normalize e).2
    unfold strength
    omega
  have hLimit : (limit e : Int) = 2*strength (Budget.normalize e).2 := by
    rw [limit,Int.natCast_mul,Int.natAbs_of_nonneg pos]
    rfl
  rw [hLimit]
  exact large

private theorem pins_empty {cs : Capacities} {bound : Nat} {gap : Int}
    (caps : Within cs bound) (lo : (bound : Int) ≤ gap) :
    ParityCore.pinsAt gap cs = [] := by
  have empty : cs.filter (fun r => decide (gap < (r.2 : Int))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr ht
    have h := of_decide_eq_true ht
    exact (not_lt_of_ge ((show (r.2 : Int) ≤ bound by exact_mod_cast caps r hr).trans lo)) h
  simp only [ParityCore.pinsAt,empty,List.map_nil]

theorem parity_step_fixed (e : Energy) (floor : AboveFloor e) :
    ParityCore.step (pad e) = some (pad e) := by
  have gap := slack_large e floor
  have pay := (recorded_limits (capacity_bound e)).1
  rw [PaidCore.record_account] at pay
  have empty := pins_empty pay gap
  have nonneg : ¬ ParityCore.remainingSlack (pad e) (ParityCore.account (pad e)) < 0 := by omega
  change ParityCore.pinsAt _ (ParityCore.account (pad e)).2 = [] at empty
  rw [ParityCore.step,ite_eq_right nonneg,empty]
  rfl

private theorem feedback_of_limits (a : Energy) (bound : Nat)
    (slack : (bound : Int) ≤ ParityCore.remainingSlack a (ParityCore.account a))
    (cap : Within (ParityCore.initial a.2) bound) : PaidCore.feedback a = some [] := by
  let r := PaidCore.record (ParityCore.initial a.2)
  let gap := ParityCore.remainingSlack a r.1
  have eq : r.1 = ParityCore.account a := PaidCore.record_account _
  have lo : (bound : Int) ≤ gap := by unfold gap; rw [eq]; exact slack
  have ⟨caps,tickets⟩ := recorded_limits cap
  have ps : ParityCore.pinsAt gap r.1.2 = [] := pins_empty caps lo
  have ts : PaidCore.tight gap r.2 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht yes
    have h := of_decide_eq_true yes
    exact (not_lt_of_ge ((show (t.1 : Int) ≤ bound by exact_mod_cast tickets t ht).trans lo)) h
  change (PaidCore.learn (ParityCore.pinsAt gap r.1.2) ((PaidCore.tight gap r.2).map Prod.snd)).map
    (fun learned => ParityCore.pinsAt gap r.1.2 ++ learned) = some []
  rw [ps,ts]
  rfl

theorem paid_feedback_empty (e : Energy) (floor : AboveFloor e) : PaidCore.feedback (pad e) = some [] :=
  feedback_of_limits _ _ (slack_large e floor) (capacity_bound e)

theorem paid_step_fixed (e : Energy) (floor : AboveFloor e) : PaidCore.step (pad e) = some (pad e) := by
  rw [PaidCore.step,paid_feedback_empty e floor]
  rfl

#print axioms parity_step_fixed
#print axioms paid_feedback_empty
#print axioms paid_step_fixed

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock
