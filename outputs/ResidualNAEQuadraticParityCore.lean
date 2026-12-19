import ResidualNAEQuadraticBudgetClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
  (Pins equations pins_hold)

set_option maxHeartbeats 1750000

abbrev Pin := Key × Bool
abbrev Capacity := Pin × Nat
abbrev Capacities := List Capacity
abbrev Account := Nat × Capacities

def without (ps : Pins) (p : Pin) : Pins := ps.filter (· != p)

def eraseRedundant (ps : Pins) (p : Pin) : Pins :=
  let candidate := without ps p
  if XORSAT.solve (equations candidate) then ps else candidate

def core (ps : Pins) : Pins := ps.foldl eraseRedundant ps

private theorem without_subset (ps : Pins) (p : Pin) : without ps p ⊆ ps :=
  fun _ h => (List.mem_filter.mp h).1

theorem eraseRedundant_sublist (ps : Pins) (p : Pin) : List.Sublist (eraseRedundant ps p) ps := by
  cases h : XORSAT.solve (equations (without ps p))
  · have reduced : eraseRedundant ps p = without ps p := by
      simp only [eraseRedundant,h,Bool.false_eq_true,ite_false]
    rw [reduced]
    exact List.filter_sublist
  · simpa only [eraseRedundant,h,ite_true] using (List.Sublist.refl ps)

private theorem scan_subset (ps candidates : Pins) : candidates.foldl eraseRedundant ps ⊆ ps := by
  induction candidates generalizing ps with
  | nil => exact List.Subset.refl _
  | cons p rest ih =>
    exact fun _ hr => (eraseRedundant_sublist ps p).subset (ih (eraseRedundant ps p) hr)

theorem core_subset (ps : Pins) : core ps ⊆ ps := scan_subset ps ps

theorem core_sublist (ps : Pins) : List.Sublist (core ps) ps := by
  have scan (rows start : Pins) : List.Sublist (rows.foldl eraseRedundant start) start := by
    induction rows generalizing start with
    | nil => exact List.Sublist.refl _
    | cons p rest ih => exact (ih (eraseRedundant start p)).trans (eraseRedundant_sublist start p)
  exact scan ps ps

private theorem scan_inconsistent (ps candidates : Pins) (h : XORSAT.solve (equations ps) = false) :
    XORSAT.solve (equations (candidates.foldl eraseRedundant ps)) = false := by
  induction candidates generalizing ps with
  | nil => exact h
  | cons p rest ih =>
    change XORSAT.solve (equations (rest.foldl eraseRedundant (eraseRedundant ps p))) = false
    apply ih
    cases result : XORSAT.solve (equations (without ps p)) <;> simp [eraseRedundant,result,h]

theorem core_inconsistent {ps : Pins} (h : XORSAT.solve (equations ps) = false) :
    XORSAT.solve (equations (core ps)) = false := scan_inconsistent ps ps h

private theorem solve_mono {ps qs : Pins} (h : ps ⊆ qs)
    (good : XORSAT.solve (equations qs) = true) : XORSAT.solve (equations ps) = true := by
  obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp good
  exact (XORSAT.solve_eq_true_iff _).mpr ⟨a,(pins_hold _ _).mpr
    (fun p hp => (pins_hold _ _).mp model p (h hp))⟩

theorem core_essential {ps : Pins} {p : Pin} (used : p ∈ core ps) :
    XORSAT.solve (equations (without (core ps) p)) = true := by
  obtain ⟨before,after,eq⟩ := List.append_of_mem (core_subset ps used)
  let mid := before.foldl eraseRedundant ps
  have path : core ps = after.foldl eraseRedundant (eraseRedundant mid p) := by
    calc
      core ps = (before ++ p::after).foldl eraseRedundant ps :=
        congrArg (List.foldl eraseRedundant ps) eq
      _ = _ := by rw [List.foldl_append,List.foldl_cons]
  cases h : XORSAT.solve (equations (without mid p)) with
  | false =>
    have erased : eraseRedundant mid p = without mid p := by simp [eraseRedundant,h]
    have included : core ps ⊆ without mid p := by
      rw [path,erased]
      exact scan_subset _ _
    have bad := (List.mem_filter.mp (included used)).2
    simp at bad
  | true =>
    have kept : eraseRedundant mid p = mid := by simp [eraseRedundant,h]
    have included : core ps ⊆ mid := by
      rw [path,kept]
      exact scan_subset _ _
    apply solve_mono _ h
    intro q hq
    obtain ⟨inside,off⟩ := List.mem_filter.mp hq
    exact List.mem_filter.mpr ⟨included inside,off⟩

def positive (r : Capacity) : Bool := r.2 != 0

def initial (es : List Coupling) : Capacities :=
  ((es.filter (fun r => r.1.1 != r.1.2)).map (fun r => ((r.1,Budget.preferred r),2*r.2.natAbs))).filter positive

def valid (cs : Capacities) : Prop := ∀ r ∈ cs, 0 < r.2

def cost (bad : Pin → Bool) (cs : Capacities) : Nat :=
  (cs.map (fun r => if bad r.1 then r.2 else 0)).sum

def pay (cs : Capacities) (ps : Pins) : Nat :=
  (((cs.filter (fun r => ps.contains r.1)).map Prod.snd).min?).getD 0

def debit (ps : Pins) (charge : Nat) (r : Capacity) : Capacity :=
  (r.1,if ps.contains r.1 then r.2 - charge else r.2)

def reduce (cs : Capacities) (ps : Pins) (charge : Nat) : Capacities :=
  (cs.map (debit ps charge)).filter positive

def tick (s : Account) : Account :=
  let ps := s.2.map Prod.fst
  if XORSAT.solve (equations ps) then s else
    let found := core ps
    let charge := pay s.2 found
    (s.1 + charge,reduce s.2 found charge)

def assess (cs : Capacities) : Account := tick^[cs.length] (0,cs)

def badPin (a : Nat → Bool) (p : Pin) : Bool := edgeBit a p.1 != p.2

theorem initial_valid (es : List Coupling) : valid (initial es) := by
  intro r hr
  exact Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp hr).2)

theorem bad_in_core (a : Nat → Bool) {ps : Pins} (h : XORSAT.solve (equations ps) = false) :
    ∃ p ∈ ps, badPin a p = true := by
  by_contra! miss
  have yes : (equations ps).Holds a := (pins_hold _ _).mpr (fun p hp => by
    have same := miss p hp
    simpa [badPin] using same)
  have found := (XORSAT.solve_eq_true_iff _).mpr ⟨a,yes⟩
  rw [h] at found
  contradiction

theorem selected_min {cs : Capacities} {ps : Pins} (sub : ps ⊆ cs.map Prod.fst)
    (unsat : XORSAT.solve (equations ps) = false) :
    (∃ r ∈ cs, r.1 ∈ ps ∧ r.2 = pay cs ps) ∧
      (∀ r ∈ cs, r.1 ∈ ps → pay cs ps ≤ r.2) := by
  let amounts := (cs.filter (fun r => ps.contains r.1)).map Prod.snd
  obtain ⟨p,hp,_⟩ := bad_in_core (fun _ => false) unsat
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp (sub hp)
  have nonempty : amounts ≠ [] := by
    have used : r.2 ∈ amounts :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,List.contains_iff_mem.mpr (eq.symm ▸ hp)⟩)
    exact fun no => by simp [no] at used
  cases h : amounts.min? with
  | none => exact (nonempty (List.min?_eq_none_iff.mp h)).elim
  | some n =>
    obtain ⟨inside,minimal⟩ := List.min?_eq_some_iff.mp h
    have eqPay : pay cs ps = n := by
      change amounts.min?.getD 0 = n
      simp only [h,Option.getD_some]
    obtain ⟨q,hq,qe⟩ := List.mem_map.mp inside
    obtain ⟨use,kept⟩ := List.mem_filter.mp hq
    refine ⟨⟨q,use,List.contains_iff_mem.mp kept,qe.trans eqPay.symm⟩,?_⟩
    intro q use kept
    rw [eqPay]
    exact minimal _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨use,List.contains_iff_mem.mpr kept⟩))

private theorem strip_zero (bad : Pin → Bool) (cs : Capacities) :
    cost bad (cs.filter positive) = cost bad cs := by
  induction cs with
  | nil => rfl
  | cons r cs ih =>
    by_cases h : r.2 = 0
    · have drop : (r::cs).filter positive = cs.filter positive := by simp [positive,h]
      rw [drop,ih]
      simp [cost,h]
    · have keep : (r::cs).filter positive = r::cs.filter positive :=
        List.filter_cons_of_pos (bne_iff_ne.mpr h)
      rw [keep]
      change (if bad r.1 then r.2 else 0) + cost bad (cs.filter positive) =
        (if bad r.1 then r.2 else 0) + cost bad cs
      rw [ih]

private theorem split_cost (bad : Pin → Bool) (cs : Capacities) (ps : Pins) (charge : Nat)
    (le : ∀ r ∈ cs, r.1 ∈ ps → charge ≤ r.2) :
    cost bad cs = cost bad (cs.map (debit ps charge)) +
      charge*((cs.filter (fun r => ps.contains r.1 && bad r.1)).length) := by
  induction cs with
  | nil => rfl
  | cons r cs ih =>
    have tail := ih (fun q hq => le q (List.mem_cons_of_mem _ hq))
    have one : (if bad r.1 then r.2 else 0) =
        (if bad (debit ps charge r).1 then (debit ps charge r).2 else 0) +
          (if ps.contains r.1 && bad r.1 then charge else 0) := by
      by_cases hm : r.1 ∈ ps
      · have low := le r List.mem_cons_self hm
        cases hb : bad r.1
        · simp [debit,hm,hb]
        · simp [debit,hm,hb]
          omega
      · simp [debit,hm]
    cases h : ps.contains r.1 && bad r.1
    · simp only [cost,List.map_cons,List.sum_cons,List.filter_cons,h,Bool.false_eq_true,ite_false] at tail one ⊢
      omega
    · simp only [cost,List.map_cons,List.sum_cons,List.filter_cons,h,ite_true,List.length_cons,
        Nat.mul_succ] at tail one ⊢
      omega

private theorem charge_sound {bad : Pin → Bool} {cs : Capacities} {ps : Pins}
    (sub : ps ⊆ cs.map Prod.fst) (unsat : XORSAT.solve (equations ps) = false)
    (violation : ∃ p ∈ ps, bad p = true) :
    pay cs ps + cost bad (reduce cs ps (pay cs ps)) ≤ cost bad cs := by
  obtain ⟨_,le⟩ := selected_min sub unsat
  obtain ⟨p,hp,wrong⟩ := violation
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (sub hp)
  have hit : r ∈ cs.filter (fun q => ps.contains q.1 && bad q.1) :=
    List.mem_filter.mpr ⟨hr,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr hp,wrong⟩⟩
  have count : 1 ≤ (cs.filter (fun q => ps.contains q.1 && bad q.1)).length :=
    List.length_pos_of_mem hit
  have weak := Nat.mul_le_mul_left (pay cs ps) count
  rw [reduce,strip_zero,split_cost _ _ _ _ le]
  omega

theorem pay_sound (a : Nat → Bool) {cs : Capacities} {ps : Pins} (sub : ps ⊆ cs.map Prod.fst)
    (unsat : XORSAT.solve (equations ps) = false) :
    pay cs ps + cost (badPin a) (reduce cs ps (pay cs ps)) ≤ cost (badPin a) cs :=
  charge_sound sub unsat (bad_in_core a unsat)

theorem pay_identity (bad : Pin → Bool) {cs : Capacities} {ps : Pins}
    (sub : ps ⊆ cs.map Prod.fst) (unsat : XORSAT.solve (equations ps) = false) :
    cost bad cs = cost bad (reduce cs ps (pay cs ps)) +
      pay cs ps * (cs.filter (fun r => ps.contains r.1 && bad r.1)).length := by
  rw [reduce,strip_zero]
  exact split_cost _ _ _ _ (selected_min sub unsat).2

theorem pay_total {cs : Capacities} {ps : Pins} (sub : ps ⊆ cs.map Prod.fst)
    (unsat : XORSAT.solve (equations ps) = false) :
    pay cs ps + ((reduce cs ps (pay cs ps)).map Prod.snd).sum ≤ (cs.map Prod.snd).sum := by
  obtain ⟨p,hp,_⟩ := bad_in_core (fun _ => false) unsat
  simpa [cost] using (charge_sound (bad := fun _ => true) sub unsat ⟨p,hp,rfl⟩)

theorem pay_decreases_rows {cs : Capacities} {ps : Pins} (proper : valid cs) (sub : ps ⊆ cs.map Prod.fst)
    (unsat : XORSAT.solve (equations ps) = false) :
    0 < pay cs ps ∧ (reduce cs ps (pay cs ps)).length < cs.length := by
  obtain ⟨⟨r,hr,member,eq⟩,_⟩ := selected_min sub unsat
  refine ⟨eq ▸ proper r hr,?_⟩
  have zero : (debit ps (pay cs ps) r).2 = 0 := by
    simp [debit,member,eq]
  have lost : debit ps (pay cs ps) r ∉ reduce cs ps (pay cs ps) := by
    intro yes
    have keep := (List.mem_filter.mp yes).2
    simp [positive,zero] at keep
  have strict : (reduce cs ps (pay cs ps)).length < (cs.map (debit ps (pay cs ps))).length := by
    have part : List.Sublist (reduce cs ps (pay cs ps)) (cs.map (debit ps (pay cs ps))) := List.filter_sublist
    have le := part.length_le
    by_contra! h
    have same := part.eq_of_length (Nat.le_antisymm le h)
    exact lost (same ▸ List.mem_map_of_mem hr)
  simpa only [List.length_map] using strict

theorem tick_bound (a : Nat → Bool) (s : Account) :
    (tick s).1 + cost (badPin a) (tick s).2 ≤ s.1 + cost (badPin a) s.2 := by
  cases h : XORSAT.solve (equations (s.2.map Prod.fst)) with
  | true => simp [tick,h]
  | false =>
    have add := pay_sound a (core_subset (s.2.map Prod.fst)) (core_inconsistent h)
    simp only [tick,h,Bool.false_eq_true,ite_false]
    omega

theorem assess_bound (a : Nat → Bool) (cs : Capacities) :
    (assess cs).1 + cost (badPin a) (assess cs).2 ≤ cost (badPin a) cs := by
  have inv (n : Nat) : (tick^[n] (0,cs)).1 + cost (badPin a) (tick^[n] (0,cs)).2 ≤ cost (badPin a) cs := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (tick_bound a _).trans ih
  exact inv cs.length

theorem tick_total (s : Account) :
    (tick s).1 + ((tick s).2.map Prod.snd).sum ≤ s.1 + (s.2.map Prod.snd).sum := by
  cases h : XORSAT.solve (equations (s.2.map Prod.fst)) with
  | true => simp [tick,h]
  | false =>
    have bound := pay_total (core_subset (s.2.map Prod.fst)) (core_inconsistent h)
    simp only [tick,h,Bool.false_eq_true,ite_false]
    omega

theorem tick_pins_subset (s : Account) :
    (tick s).2.map Prod.fst ⊆ s.2.map Prod.fst := by
  cases h : XORSAT.solve (equations (s.2.map Prod.fst)) with
  | true => simp [tick,h]
  | false =>
    intro p hp
    simp only [tick,h,Bool.false_eq_true,ite_false] at hp
    obtain ⟨r,hr,found⟩ := List.mem_map.mp hp
    obtain ⟨before,old,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    exact List.mem_map.mpr ⟨before,old,found⟩

theorem tick_valid {s : Account} (h : valid s.2) : valid (tick s).2 := by
  cases eq : XORSAT.solve (equations (s.2.map Prod.fst)) with
  | true => simpa [tick,eq] using h
  | false =>
    intro r hr
    simp only [tick,eq,Bool.false_eq_true,ite_false] at hr
    exact Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp hr).2)

theorem assess_consistent {cs : Capacities} (h : valid cs) :
    XORSAT.solve (equations ((assess cs).2.map Prod.fst)) = true := by
  have stop (s : Account) (n : Nat) (fit : valid s.2) (enough : s.2.length ≤ n) :
      XORSAT.solve (equations (((tick^[n] s).2).map Prod.fst)) = true := by
    induction n generalizing s with
    | zero =>
      have empty : s.2 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
      have yes : XORSAT.solve (equations []) = true := by decide +kernel
      simpa only [Function.iterate_zero_apply,empty,List.map_nil] using yes
    | succ n ih =>
      cases eq : XORSAT.solve (equations (s.2.map Prod.fst)) with
      | true =>
        have stay : tick s = s := by simp [tick,eq]
        rwa [Function.iterate_fixed stay]
      | false =>
        have short := (pay_decreases_rows fit (core_subset (s.2.map Prod.fst)) (core_inconsistent eq)).2
        rw [Function.iterate_succ_apply]
        apply ih _ (tick_valid fit)
        simp only [tick,eq,Bool.false_eq_true,ite_false]
        omega
  exact stop (0,cs) cs.length h le_rfl

#print axioms core_inconsistent
#print axioms core_sublist
#print axioms core_essential
#print axioms pay_sound
#print axioms pay_identity
#print axioms pay_total
#print axioms pay_decreases_rows
#print axioms assess_bound
#print axioms assess_consistent

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore
