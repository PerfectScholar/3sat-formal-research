import ResidualNAEQuadraticParityCoreTrace

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Trace

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Pins equations)

set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev P := encPin
private abbrev Ps := encPins
private abbrev R := encCapacity
private abbrev Rs := encCapacities
private abbrev A := encAccount

abbrev encEvent := encPair N Ps
abbrev encEvents := encList encEvent
abbrev encState := encPair A encEvents

theorem selected_pins_poly : ComputableInPolyTime
    (fun p : Capacities×Pins=>selectedPins p.1 p.2) (encPair Rs Ps) Ps := by
  let X := encPair Rs Ps
  let row := snd X R
  let chosen := contains (fst X R).snd' row.fst'
  let kept := filterWithInput (test:=fun (p : Capacities×Pins) r=>p.2.contains r.1) (fst Rs Ps) chosen
  exact (map (fst P N)).comp kept

theorem record_poly : ComputableInPolyTime record encState encState := by
  let E := encEvents
  let S := encState
  let rows := (fst A E).snd'
  let ps := (map (fst P N)).comp rows
  let X := encPair S Ps
  let frame := fst S Ps
  let found := snd S Ps
  let bank := frame.fst'.snd'
  let price := pay_poly.comp (bank.prod found)
  let remain := reduce_poly.comp ((found.prod price).prod bank)
  let event := price.prod (selected_pins_poly.comp (bank.prod found))
  let settle := ((binary_add' frame.fst'.fst' price).prod remain).prod (cons' event frame.snd')
  exact (pins_solver_poly.comp ps).ite id' (settle.comp (id'.prod (core_poly.comp ps)))

private theorem pins_encoding (cs : Capacities) :
    (Ps (cs.map Prod.fst)).length≤(Rs cs).length := by
  induction cs with
  | nil => exact le_rfl
  | cons r cs ih =>
    rw [List.map_cons,length_encList,length_encList]
    simp only [List.map_cons,List.sum_cons]
    rw [←length_encList,←length_encList]
    have head : (P r.1).length≤(R r).length := length_le_encPair_left P N r
    change 2*(P r.1).length+1+(Ps (cs.map Prod.fst)).length ≤ 2*(R r).length+1+(Rs cs).length
    omega

theorem selected_encoding (cs : Capacities) (ps : Pins) :
    (Ps (selectedPins cs ps)).length≤(Rs cs).length :=
  (pins_encoding (cs.filter (fun r=>ps.contains r.1))).trans (list_encoding_le R List.filter_sublist)

theorem event_encoding (cs : Capacities) (ps : Pins) (sub : ps⊆cs.map Prod.fst)
    (unsat : XORSAT.solve (equations ps)=false) :
    (encEvent (pay cs ps,selectedPins cs ps)).length≤3*(Rs cs).length+1 := by
  obtain ⟨⟨r,rm,_,eq⟩,_⟩ := selected_min sub unsat
  have fee : (N (pay cs ps)).length≤(Rs cs).length := by
    rw [←eq]
    exact (length_le_encPair_right P N r).trans (length_le_encList_of_mem R rm)
  have pins := selected_encoding cs ps
  rw [length_encPair]
  change 2*(N (pay cs ps)).length+1+(Ps (selectedPins cs ps)).length ≤ 3*(Rs cs).length+1
  omega

theorem record_log_growth (s : State) :
    (encEvents (record s).2).length≤(encEvents s.2).length+6*(Rs s.1.2).length+3 := by
  cases h : XORSAT.solve (equations (s.1.2.map Prod.fst)) with
  | true => simp [record,h]; omega
  | false =>
    have e := event_encoding s.1.2 _ (core_subset (s.1.2.map Prod.fst)) (core_inconsistent h)
    simp only [record,h,Bool.false_eq_true,ite_false]
    rw [encList_cons,List.length_append,length_frame]
    change 2*(encEvent (pay s.1.2 (core (s.1.2.map Prod.fst)),
      selectedPins s.1.2 (core (s.1.2.map Prod.fst)))).length+1+(encEvents s.2).length ≤ _
    omega

private theorem iterate_account (cs : Capacities) (i : Nat) :
    (record^[i] ((0,cs),[])).1=ParityCore.tick^[i] (0,cs) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',record_account,ih,Function.iterate_succ_apply']

private theorem iterate_rows (cs : Capacities) (i : Nat) :
    (Rs (record^[i] ((0,cs),[])).1.2).length≤(Rs cs).length := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',record_account]
    exact (tick_encoding_le _).trans ih

theorem log_bound (cs : Capacities) (i : Nat) :
    (encEvents (record^[i] ((0,cs),[])).2).length ≤ i*(6*(Rs cs).length+3) := by
  induction i with
  | zero => simp [encEvents,length_encList]
  | succ i ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul]
    have growth := record_log_growth (record^[i] ((0,cs),[]))
    have rows := iterate_rows cs i
    omega

def traceCap (n : Nat) : Nat := n*(6*n+3)+10*n+15

theorem trace_storage (cs : Capacities) (i : Nat) (h : i≤cs.length) :
    (encState (record^[i] ((0,cs),[]))).length≤traceCap (Rs cs).length := by
  have rows : cs.length≤(Rs cs).length := length_le_length_encList R cs
  have count : i≤(Rs cs).length := h.trans rows
  have log : (encEvents (record^[i] ((0,cs),[])).2).length ≤
      (Rs cs).length*(6*(Rs cs).length+3) := (log_bound cs i).trans (Nat.mul_le_mul_right _ count)
  have acc : (A (record^[i] ((0,cs),[])).1).length ≤ storageCap (Rs cs).length := by
    rw [iterate_account]
    exact storage_reachable cs i
  rw [length_encPair]
  change 2*(A (record^[i] ((0,cs),[])).1).length+1+(encEvents (record^[i] ((0,cs),[])).2).length ≤ _
  unfold traceCap storageCap at *
  omega

theorem trace_cap_poly :
    PolyBounded (fun cs : Capacities=>(Rs cs).length) (fun cs=>traceCap (Rs cs).length) := by
  let n : PolyBounded (fun cs : Capacities=>(Rs cs).length) (fun cs=>(Rs cs).length) := .self
  exact ((n.mul (((PolyBounded.const 6).mul n).add (.const 3))).add ((PolyBounded.const 10).mul n)).add (.const 15)

theorem run_poly : ComputableInPolyTime run Rs encState :=
  ComputableInPolyTime.iterate (count:=List.length) (init:=fun cs=>((0,cs),[])) (step:=record)
    (length_list R) (((const 0).prod id').prod (const [])) record_poly trace_cap_poly
    (fun cs i hi=>trace_storage cs i hi)

#print axioms selected_pins_poly
#print axioms record_poly
#print axioms trace_storage
#print axioms run_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Trace
