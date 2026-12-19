import ResidualNAEQuadraticParityCoreSignedCliqueBalance

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.Invoice

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations)
open Trace (badCount selectedPins selected_count selected_live)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

abbrev Event := Nat×(List Pin×Option Vertices)
abbrev State := Account×List Event

def lower (e : Event) : Nat :=
  match e.2.2 with
  | none => 1
  | some ls => cliqueFloor ls.length

def record (s : State) : State :=
  let ps := s.1.2.map Prod.fst
  match choose ps with
  | some ls =>
    let picked := cliquePins ls
    let fee := pay s.1.2 picked
    ((s.1.1+fee*cliqueFloor ls.length,reduce s.1.2 picked fee),
      (fee,(selectedPins s.1.2 picked,some ls))::s.2)
  | none =>
    if XORSAT.solve (equations ps) then s else
      let picked := core ps
      let fee := pay s.1.2 picked
      ((s.1.1+fee,reduce s.1.2 picked fee),(fee,(selectedPins s.1.2 picked,none))::s.2)

def run (cs : Capacities) : State := record^[cs.length] ((0,cs),[])

def paid (es : List Event) : Nat := (es.map (fun e=>e.1*lower e)).sum

def eventsCost (a : Nat→Bool) (es : List Event) : Nat :=
  (es.map (fun e=>e.1*badCount (badPin a) e.2.1)).sum

def excess (a : Nat→Bool) (es : List Event) : Nat :=
  (es.map (fun e=>e.1*(badCount (badPin a) e.2.1-lower e))).sum

def GoodEvent (e : Event) : Prop :=
  0<e.1 ∧ (∀ a : Nat→Bool,lower e≤badCount (badPin a) e.2.1) ∧
  ∀ ls,e.2.2=some ls→4≤ls.length ∧
    ∀ a : Nat→Bool,badCount (badPin a) (cliquePins ls)≤badCount (badPin a) e.2.1

theorem record_account (s : State) : (record s).1=SignedClique.tick s.1 := by
  cases h : choose (s.1.2.map Prod.fst) with
  | some ls => simp [record,SignedClique.tick,h]
  | none =>
    cases eq : XORSAT.solve (equations (s.1.2.map Prod.fst)) <;>
      simp [record,SignedClique.tick,h,ParityCore.tick,eq]

theorem run_account (cs : Capacities) : (run cs).1=SignedClique.assess cs := by
  have eq (i : Nat) : (record^[i] ((0,cs),[])).1=SignedClique.tick^[i] (0,cs) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',record_account,ih,Function.iterate_succ_apply']
  exact eq cs.length

theorem record_exact (a : Nat→Bool) (s : State) :
    cost (badPin a) (record s).1.2+eventsCost a (record s).2=
      cost (badPin a) s.1.2+eventsCost a s.2 := by
  cases h : choose (s.1.2.map Prod.fst) with
  | some ls =>
    obtain ⟨width,_,sub⟩ := choose_data h
    have split := pay_identity (badPin a) sub (clique_inconsistent width)
    simp only [record,h,eventsCost,List.map_cons,List.sum_cons,selected_count]
    omega
  | none =>
    cases eq : XORSAT.solve (equations (s.1.2.map Prod.fst)) with
    | true => simp [record,h,eq]
    | false =>
      have split := pay_identity (badPin a) (core_subset (s.1.2.map Prod.fst)) (core_inconsistent eq)
      simp only [record,h,eq,Bool.false_eq_true,ite_false,eventsCost,List.map_cons,List.sum_cons,selected_count]
      omega

theorem record_paid (s : State) (p : paid s.2=s.1.1) :
    paid (record s).2=(record s).1.1 := by
  cases h : choose (s.1.2.map Prod.fst) with
  | some ls => simp [record,h,paid,lower] at p ⊢; omega
  | none =>
    cases eq : XORSAT.solve (equations (s.1.2.map Prod.fst)) with
    | true => simpa [record,h,eq] using p
    | false => simp [record,h,eq,paid,lower] at p ⊢; omega

theorem record_good (s : State) (v : valid s.1.2) (g : ∀ e∈s.2,GoodEvent e) :
    ∀ e∈(record s).2,GoodEvent e := by
  cases h : choose (s.1.2.map Prod.fst) with
  | some ls =>
    obtain ⟨width,nd,sub⟩ := choose_data h
    intro e em
    simp only [record,h] at em
    rcases List.mem_cons.mp em with rfl | tail
    · refine ⟨(pay_decreases_rows v sub (clique_inconsistent width)).1,?_,?_⟩
      · intro a
        change cliqueFloor ls.length≤badCount (badPin a) (selectedPins s.1.2 (cliquePins ls))
        rw [selected_count]
        exact (clique_lower a ls (by omega)).trans (selected_count_le _ nd sub)
      · intro qs eq
        have same : ls=qs := Option.some.inj eq
        subst qs
        refine ⟨width,fun a=>?_⟩
        rw [selected_count]
        exact selected_count_le _ nd sub
    · exact g e tail
  | none =>
    cases h2 : XORSAT.solve (equations (s.1.2.map Prod.fst)) with
    | true => simpa [record,h,h2] using g
    | false =>
      intro e em
      simp only [record,h,h2,Bool.false_eq_true,ite_false] at em
      rcases List.mem_cons.mp em with rfl | tail
      · refine ⟨(pay_decreases_rows v (core_subset _) (core_inconsistent h2)).1,?_,?_⟩
        · intro a
          exact selected_live _ _ (core_subset _) (core_inconsistent h2) a
        · intro qs eq
          contradiction
      · exact g e tail

theorem run_invariants (cs : Capacities) (v : valid cs) (a : Nat→Bool) :
    cost (badPin a) (run cs).1.2+eventsCost a (run cs).2=cost (badPin a) cs ∧
    paid (run cs).2=(run cs).1.1 ∧
    (∀ e∈(run cs).2,GoodEvent e) := by
  have inv (i : Nat) :
      let s := record^[i] ((0,cs),[])
      cost (badPin a) s.1.2+eventsCost a s.2=cost (badPin a) cs ∧
      paid s.2=s.1.1 ∧ valid s.1.2 ∧ (∀ e∈s.2,GoodEvent e) := by
    induction i with
    | zero => exact ⟨by simp [eventsCost],rfl,v,by simp⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨eq,p,v',g⟩ := ih
      exact ⟨(record_exact a _).trans eq,record_paid _ p,by rw [record_account]; exact tick_valid v',
        record_good _ v' g⟩
  obtain ⟨eq,p,_,g⟩ := inv cs.length
  exact ⟨eq,p,g⟩

theorem split_events (a : Nat→Bool) (es : List Event) (g : ∀ e∈es,GoodEvent e) :
    eventsCost a es=paid es+excess a es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h := (g e List.mem_cons_self).2.1 a
    have tail := ih (fun q qm=>g q (List.mem_cons_of_mem _ qm))
    have split : e.1*badCount (badPin a) e.2.1 =
        e.1*lower e+e.1*(badCount (badPin a) e.2.1-lower e) := by
      rw [←Nat.mul_add,Nat.add_sub_of_le h]
    simp only [eventsCost,paid,excess,List.map_cons,List.sum_cons] at tail ⊢
    omega

theorem zero_excess (a : Nat→Bool) (es : List Event) (g : ∀ e∈es,GoodEvent e) :
    excess a es=0↔∀ e∈es,badCount (badPin a) e.2.1=lower e := by
  induction es with
  | nil => simp [excess]
  | cons e es ih =>
    have h := g e List.mem_cons_self
    have lowerBound := h.2.1 a
    have pos := h.1
    have tail := ih (fun q qm=>g q (List.mem_cons_of_mem _ qm))
    have head : e.1*(badCount (badPin a) e.2.1-lower e)=0↔badCount (badPin a) e.2.1=lower e := by
      rw [Nat.mul_eq_zero,Nat.sub_eq_zero_iff_le]
      omega
    change e.1*(badCount (badPin a) e.2.1-lower e)+excess a es=0↔_
    rw [Nat.add_eq_zero_iff,head,tail,List.forall_mem_cons]

theorem exact_surplus (cs : Capacities) (v : valid cs) (a : Nat→Bool) :
    cost (badPin a) cs=(SignedClique.assess cs).1+cost (badPin a) (SignedClique.assess cs).2+
      excess a (run cs).2 := by
  obtain ⟨eq,p,g⟩ := run_invariants cs v a
  rw [split_events a _ g,p,run_account] at eq
  omega

theorem saturation_exact (cs : Capacities) (v : valid cs) (a : Nat→Bool) :
    cost (badPin a) cs≤(SignedClique.assess cs).1↔
      cost (badPin a) (SignedClique.assess cs).2=0 ∧
      ∀ e∈(run cs).2,badCount (badPin a) e.2.1=lower e := by
  rw [exact_surplus cs v a,←zero_excess a _ (run_invariants cs v a).2.2]
  omega

theorem event_balance (cs : Capacities) (v : valid cs) (a : Nat→Bool)
    (fit : cost (badPin a) cs≤(SignedClique.assess cs).1)
    (e : Event) (used : e∈(run cs).2) (ls : Vertices) (kind : e.2.2=some ls) :
    |tally a ls|≤1 := by
  have g := (run_invariants cs v a).2.2 e used
  obtain ⟨width,count⟩ := g.2.2 ls kind
  have exactCost := (saturation_exact cs v a).mp fit |>.2 e used
  have low := clique_lower a ls (by omega)
  have above := count a
  have target : lower e=cliqueFloor ls.length := by simp [lower,kind]
  apply (tight_iff a ls (by omega)).mp
  omega

#print axioms run_account
#print axioms run_invariants
#print axioms exact_surplus
#print axioms saturation_exact
#print axioms event_balance

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.Invoice


