import ResidualNAEQuadraticParityCoreNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Trace

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Pins equations)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

abbrev Event := Nat×Pins
abbrev State := Account×List Event

def selectedPins (cs : Capacities) (ps : Pins) : Pins :=
  (cs.filter (fun r=>ps.contains r.1)).map Prod.fst

def badCount (bad : Pin→Bool) (ps : Pins) : Nat := (ps.filter bad).length

def eventCost (bad : Pin→Bool) (e : Event) : Nat := e.1*badCount bad e.2

def eventExcess (bad : Pin→Bool) (e : Event) : Nat := e.1*(badCount bad e.2-1)

def fees (es : List Event) : Nat := (es.map Prod.fst).sum

def eventsCost (bad : Pin→Bool) (es : List Event) : Nat := (es.map (eventCost bad)).sum

def excess (bad : Pin→Bool) (es : List Event) : Nat := (es.map (eventExcess bad)).sum

def record (s : State) : State :=
  let ps := s.1.2.map Prod.fst
  if XORSAT.solve (equations ps) then s else
    let found := core ps
    let charge := pay s.1.2 found
    ((s.1.1+charge,reduce s.1.2 found charge),(charge,selectedPins s.1.2 found)::s.2)

def run (cs : Capacities) : State := record^[cs.length] ((0,cs),[])

theorem record_account (s : State) : (record s).1=ParityCore.tick s.1 := by
  cases h : XORSAT.solve (equations (s.1.2.map Prod.fst)) <;> simp [record,ParityCore.tick,h]

theorem run_account (cs : Capacities) : (run cs).1=assess cs := by
  have eq (i : Nat) : (record^[i] ((0,cs),[])).1=ParityCore.tick^[i] (0,cs) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',record_account,ih,Function.iterate_succ_apply']
  exact eq cs.length

theorem selected_count (bad : Pin→Bool) (cs : Capacities) (ps : Pins) :
    badCount bad (selectedPins cs ps)=(cs.filter (fun r=>ps.contains r.1 && bad r.1)).length := by
  simp [badCount,selectedPins,List.filter_map,List.filter_filter,Function.comp_def,Bool.and_comm]

theorem record_exact (bad : Pin→Bool) (s : State) :
    cost bad (record s).1.2+eventsCost bad (record s).2=
      cost bad s.1.2+eventsCost bad s.2 := by
  cases h : XORSAT.solve (equations (s.1.2.map Prod.fst)) with
  | true => simp [record,h]
  | false =>
    have id := pay_identity bad (core_subset (s.1.2.map Prod.fst)) (core_inconsistent h)
    simp only [record,h,Bool.false_eq_true,ite_false,eventsCost,List.map_cons,List.sum_cons,eventCost,
      selected_count]
    omega

theorem run_exact (cs : Capacities) (bad : Pin→Bool) :
    cost bad cs=cost bad (run cs).1.2+eventsCost bad (run cs).2 := by
  have eq (i : Nat) :
      cost bad (record^[i] ((0,cs),[])).1.2+eventsCost bad (record^[i] ((0,cs),[])).2=cost bad cs := by
    induction i with
    | zero => simp [eventsCost]
    | succ i ih => rw [Function.iterate_succ_apply',record_exact,ih]
  exact (eq cs.length).symm

theorem record_fees (s : State) (eq : fees s.2=s.1.1) : fees (record s).2=(record s).1.1 := by
  cases h : XORSAT.solve (equations (s.1.2.map Prod.fst)) with
  | true => simpa [record,h] using eq
  | false =>
    simp [record,h,fees] at eq ⊢
    omega

theorem run_fees (cs : Capacities) : fees (run cs).2=(run cs).1.1 := by
  have eq (i : Nat) : fees (record^[i] ((0,cs),[])).2=(record^[i] ((0,cs),[])).1.1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply']; exact record_fees _ ih
  exact eq cs.length

def Admissible (e : Event) : Prop := 0<e.1 ∧ ∀ a : Nat→Bool,0<badCount (badPin a) e.2

theorem selected_live (cs : Capacities) (ps : Pins) (sub : ps⊆cs.map Prod.fst)
    (unsat : XORSAT.solve (equations ps)=false) (a : Nat→Bool) :
    0<badCount (badPin a) (selectedPins cs ps) := by
  obtain ⟨p,pm,bad⟩ := bad_in_core a unsat
  obtain ⟨r,rm,rfl⟩ := List.mem_map.mp (sub pm)
  have used : r∈cs.filter (fun q=>ps.contains q.1 && badPin a q.1) :=
    List.mem_filter.mpr ⟨rm,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr pm,bad⟩⟩
  rw [selected_count]
  exact List.length_pos_of_mem used

theorem record_admissible (s : State) (good : valid s.1.2) (prior : ∀ e∈s.2,Admissible e) :
    ∀ e∈(record s).2,Admissible e := by
  cases h : XORSAT.solve (equations (s.1.2.map Prod.fst)) with
  | true => simpa [record,h] using prior
  | false =>
    intro e em
    simp only [record,h,Bool.false_eq_true,ite_false] at em
    rcases List.mem_cons.mp em with rfl | tail
    · let ps := core (s.1.2.map Prod.fst)
      have sub := core_subset (s.1.2.map Prod.fst)
      have unsat := core_inconsistent h
      exact ⟨(pay_decreases_rows good sub unsat).1,selected_live s.1.2 ps sub unsat⟩
    · exact prior e tail

theorem run_admissible (cs : Capacities) (g : valid cs) :
    ∀ e∈(run cs).2,Admissible e := by
  have inv (i : Nat) : valid (record^[i] ((0,cs),[])).1.2 ∧
      (∀ e∈(record^[i] ((0,cs),[])).2,Admissible e) := by
    induction i with
    | zero => exact ⟨g,by simp⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨by rw [record_account]; exact tick_valid ih.1,record_admissible _ ih.1 ih.2⟩
  exact (inv cs.length).2

theorem event_split (a : Nat→Bool) (e : Event) (g : Admissible e) :
    eventCost (badPin a) e=e.1+eventExcess (badPin a) e := by
  have count := g.2 a
  unfold eventCost eventExcess
  have eq : badCount (badPin a) e.2=1+(badCount (badPin a) e.2-1) := by omega
  conv_lhs => rw [eq,Nat.mul_add,Nat.mul_one]

theorem trace_split (a : Nat→Bool) (es : List Event) (g : ∀ e∈es,Admissible e) :
    eventsCost (badPin a) es=fees es+excess (badPin a) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have head := event_split a e (g e List.mem_cons_self)
    have tail := ih (fun q qm=>g q (List.mem_cons_of_mem _ qm))
    change eventCost (badPin a) e+eventsCost (badPin a) es=
      e.1+fees es+(eventExcess (badPin a) e+excess (badPin a) es)
    omega

theorem exact_surplus (cs : Capacities) (a : Nat→Bool) (g : valid cs) :
    cost (badPin a) cs=(assess cs).1+cost (badPin a) (assess cs).2+excess (badPin a) (run cs).2 := by
  have exactCost := run_exact cs (badPin a)
  rw [trace_split a _ (run_admissible cs g),run_fees,run_account] at exactCost
  omega

theorem excess_zero_iff (a : Nat→Bool) (es : List Event) (g : ∀ e∈es,Admissible e) :
    excess (badPin a) es=0↔∀ e∈es,badCount (badPin a) e.2=1 := by
  induction es with
  | nil => simp [excess]
  | cons e es ih =>
    have head := g e List.mem_cons_self
    have tail := ih (fun q qm=>g q (List.mem_cons_of_mem _ qm))
    have one : eventExcess (badPin a) e=0↔badCount (badPin a) e.2=1 := by
      have pos := head.1
      have count := head.2 a
      simp only [eventExcess,Nat.mul_eq_zero,Nat.sub_eq_zero_iff_le]
      omega
    change eventExcess (badPin a) e+excess (badPin a) es=0↔_
    rw [Nat.add_eq_zero_iff,one,tail,List.forall_mem_cons]

theorem saturation_exact (cs : Capacities) (a : Nat→Bool) (g : valid cs) :
    cost (badPin a) cs≤(assess cs).1↔
      cost (badPin a) (assess cs).2=0 ∧ ∀ e∈(run cs).2,badCount (badPin a) e.2=1 := by
  rw [exact_surplus cs a g,←excess_zero_iff a _ (run_admissible cs g)]
  omega

#print axioms run_account
#print axioms run_exact
#print axioms run_fees
#print axioms run_admissible
#print axioms exact_surplus
#print axioms saturation_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Trace
