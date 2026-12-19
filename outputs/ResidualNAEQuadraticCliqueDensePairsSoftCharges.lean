import ResidualNAEQuadraticCliqueDensePairsSoftLock

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock

open Cslib Cslib.Logic.PL Cslib.Complexity
open ParityCore (Capacity Capacities Account Pin)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Pins equations pins_hold)

set_option maxHeartbeats 4200000

def SimplePins (ps : Pins) : Prop :=
  (ps.map Prod.fst).Nodup ∧ ∀ p ∈ ps, p.1.1 < p.1.2

private theorem simple_sublist {ps qs : Pins} (h : ps.Sublist qs) (clean : SimplePins qs) :
    SimplePins ps :=
  ⟨clean.1.sublist (h.map Prod.fst),fun p hp => clean.2 p (h.subset hp)⟩

private theorem first_pin_model (p : Pin) (off : p.1.1 ≠ p.1.2) :
    edgeBit (fun x => if x = p.1.1 then p.2 else false) p.1 = p.2 := by
  simp [edgeBit,off.symm]

private theorem two_pins_model {p q : Pin} (pOrdered : p.1.1 < p.1.2) (qOrdered : q.1.1 < q.1.2)
    (off : p.1 ≠ q.1) : ∃ a, edgeBit a p.1 = p.2 ∧ edgeBit a q.1 = q.2 := by
  let a := fun x => if x = p.1.1 then p.2 else false
  have fits : edgeBit a p.1 = p.2 := first_pin_model p pOrdered.ne
  have fresh : (q.1.1 ≠ p.1.1 ∧ q.1.1 ≠ p.1.2) ∨ (q.1.2 ≠ p.1.1 ∧ q.1.2 ≠ p.1.2) := by
    have apart : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun eq => off (Prod.ext eq.1 eq.2)
    omega
  rcases fresh with ⟨u,v⟩ | ⟨u,v⟩
  · let b := Function.update a q.1.1 (q.2 ^^ a q.1.2)
    refine ⟨b,?_,?_⟩
    · simpa [b,edgeBit,Ne.symm u,Ne.symm v] using fits
    · simp only [b,edgeBit,Function.update_of_ne qOrdered.ne',Function.update_self]
      cases q.2 <;> cases a q.1.2 <;> rfl
  · let b := Function.update a q.1.2 (q.2 ^^ a q.1.1)
    refine ⟨b,?_,?_⟩
    · simpa [b,edgeBit,Ne.symm u,Ne.symm v] using fits
    · simp only [b,edgeBit,Function.update_of_ne qOrdered.ne,Function.update_self]
      cases q.2 <;> cases a q.1.1 <;> rfl

theorem inconsistent_width {ps : Pins} (clean : SimplePins ps)
    (unsat : XORSAT.solve (equations ps) = false) : 3 ≤ ps.length := by
  obtain _ | ⟨p,_ | ⟨q,_ | ⟨r,tail⟩⟩⟩ := ps
  · have yes : XORSAT.solve (equations ([] : Pins)) = true :=
      (XORSAT.solve_eq_true_iff _).mpr ⟨fun _ => false,(pins_hold _ _).mpr (by simp)⟩
    rw [yes] at unsat
    cases unsat
  · have yes : XORSAT.solve (equations [p]) = true :=
      (XORSAT.solve_eq_true_iff _).mpr ⟨_,
        (pins_hold _ _).mpr (by
          intro r hr
          have eq := List.mem_singleton.mp hr
          subst r
          exact first_pin_model p (clean.2 p (by simp)).ne)⟩
    rw [yes] at unsat
    cases unsat
  · have off : p.1 ≠ q.1 := by
      intro h
      have no := (List.nodup_cons.mp clean.1).1
      exact no (by simp [h])
    obtain ⟨a,one,two⟩ := two_pins_model (clean.2 p (by simp)) (clean.2 q (by simp)) off
    have yes : XORSAT.solve (equations [p,q]) = true :=
      (XORSAT.solve_eq_true_iff _).mpr ⟨a,(pins_hold _ _).mpr (by
        intro r hr
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl
        · exact one
        · exact two)⟩
    rw [yes] at unsat
    cases unsat
  · simp

def capacityMass (cs : Capacities) : Nat := (cs.map Prod.snd).sum

private theorem mass_strip (cs : Capacities) : capacityMass (cs.filter ParityCore.positive) = capacityMass cs := by
  induction cs with
  | nil => rfl
  | cons r rs ih =>
    by_cases zero : r.2 = 0
    · have hit : ParityCore.positive r = false := by simp [ParityCore.positive,zero]
      simp [hit,capacityMass,zero] at ih ⊢
      exact ih
    · have hit : ParityCore.positive r = true := by simp [ParityCore.positive,zero]
      simp [hit,capacityMass] at ih ⊢
      exact ih

private theorem debit_mass (cs : Capacities) (ps : Pins) (fee : Nat)
    (bound : ∀ r ∈ cs, r.1 ∈ ps → fee ≤ r.2) :
    capacityMass cs = capacityMass (cs.map (ParityCore.debit ps fee)) +
      fee * (cs.filter fun r => ps.contains r.1).length := by
  induction cs with
  | nil => simp [capacityMass]
  | cons r rs ih =>
    have tail := ih (fun r hr => bound r (List.mem_cons_of_mem _ hr))
    by_cases selected : r.1 ∈ ps
    · have low := bound r List.mem_cons_self selected
      simp [capacityMass,ParityCore.debit,selected,Nat.mul_succ] at tail ⊢
      omega
    · simp [capacityMass,ParityCore.debit,selected] at tail ⊢
      omega

private theorem reduce_pins_sublist (cs : Capacities) (ps : Pins) (fee : Nat) :
    ((ParityCore.reduce cs ps fee).map Prod.fst).Sublist (cs.map Prod.fst) := by
  have h := (List.filter_sublist (l := cs.map (ParityCore.debit ps fee)) (p := ParityCore.positive)).map Prod.fst
  simpa only [ParityCore.reduce,List.map_map,Function.comp_def,ParityCore.debit] using h

theorem three_pay {cs : Capacities} {ps : Pins} (clean : SimplePins ps)
    (sub : ps ⊆ cs.map Prod.fst) (unsat : XORSAT.solve (equations ps) = false) :
    3 * ParityCore.pay cs ps + capacityMass (ParityCore.reduce cs ps (ParityCore.pay cs ps)) ≤ capacityMass cs := by
  have width := inconsistent_width clean unsat
  have inFiltered : ps ⊆ (cs.filter (fun r => ps.contains r.1)).map Prod.fst := by
    intro p hp
    obtain ⟨row,hr,eq⟩ := List.mem_map.mp (sub hp)
    exact List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨hr,List.contains_iff_mem.mpr (eq.symm ▸ hp)⟩,eq⟩
  have nodup : ps.Nodup := List.Nodup.of_map Prod.fst clean.1
  have count := nodup.length_le_of_subset inFiltered
  rw [List.length_map] at count
  have taken := Nat.mul_le_mul_left (ParityCore.pay cs ps) (width.trans count)
  obtain ⟨_,choose⟩ := ParityCore.selected_min sub unsat
  have mass := debit_mass cs ps (ParityCore.pay cs ps) choose
  rw [ParityCore.reduce,mass_strip]
  omega

private theorem tick_three (s : Account) (clean : SimplePins (s.2.map Prod.fst)) :
    SimplePins ((ParityCore.tick s).2.map Prod.fst) ∧
      3*(ParityCore.tick s).1 + capacityMass (ParityCore.tick s).2 ≤ 3*s.1 + capacityMass s.2 := by
  let ps := s.2.map Prod.fst
  cases h : XORSAT.solve (equations ps) with
  | true =>
    have same : ParityCore.tick s = s := by simp [ParityCore.tick,show XORSAT.solve (equations (s.2.map Prod.fst)) = true from h]
    rw [same]
    exact ⟨clean,le_rfl⟩
  | false =>
    let found := ParityCore.core ps
    let fee := ParityCore.pay s.2 found
    have h' : XORSAT.solve (equations (s.2.map Prod.fst)) = false := h
    have same : ParityCore.tick s = (s.1+fee,ParityCore.reduce s.2 found fee) := by
      simp [ParityCore.tick,h',fee,found,ps]
    have bound := three_pay (simple_sublist (ParityCore.core_sublist ps) clean)
      (ParityCore.core_subset ps) (ParityCore.core_inconsistent h)
    rw [same]
    refine ⟨simple_sublist (reduce_pins_sublist _ _ _) clean,?_⟩
    change 3*fee + capacityMass (ParityCore.reduce s.2 found fee) ≤ capacityMass s.2 at bound
    change 3*(s.1+fee) + capacityMass (ParityCore.reduce s.2 found fee) ≤ _
    omega

theorem assess_three (cs : Capacities) (clean : SimplePins (cs.map Prod.fst)) :
    3*(ParityCore.assess cs).1 + capacityMass (ParityCore.assess cs).2 ≤ capacityMass cs := by
  have loop (i : Nat) :
      let s := ParityCore.tick^[i] ((0,cs) : Account)
      SimplePins (s.2.map Prod.fst) ∧ 3*s.1 + capacityMass s.2 ≤ capacityMass cs := by
    induction i with
    | zero => exact ⟨clean,by simp⟩
    | succ i ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply']
      exact ⟨(tick_three _ ih.1).1,(tick_three _ ih.1).2.trans ih.2⟩
  exact (loop _).2

#print axioms inconsistent_width
#print axioms three_pay
#print axioms assess_three

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock
