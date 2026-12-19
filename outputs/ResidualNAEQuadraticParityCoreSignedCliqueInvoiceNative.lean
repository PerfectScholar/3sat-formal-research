import ResidualNAEQuadraticParityCoreSignedCliqueTrace
import ResidualNAEQuadraticParityCoreSignedCliqueNative
import ResidualNAEQuadraticParityCoreTraceNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.Invoice

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations)
open Trace (selectedPins selected_pins_poly)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev P := encPin
private abbrev Ps := encPins
private abbrev R := encCapacity
private abbrev Rs := encCapacities
private abbrev A := encAccount
private abbrev Ls := encList (encPair N B)
private abbrev Ev := encPair N (encPair Ps (encOption Ls))
private abbrev Es := encList Ev
private abbrev S := encPair A Es

def emit (cs : Capacities) : List Event :=
  let ps := cs.map Prod.fst
  match choose ps with
  | some ls => let picked:=cliquePins ls
               [(pay cs picked,(selectedPins cs picked,some ls))]
  | none => if XORSAT.solve (equations ps) then [] else
      let picked:=core ps
      [(pay cs picked,(selectedPins cs picked,none))]

theorem record_eq (s : State) : record s=(SignedClique.tick s.1,emit s.1.2++s.2) := by
  cases h : choose (s.1.2.map Prod.fst) with
  | some ls => simp [record,SignedClique.tick,emit,h]
  | none =>
    cases eq : XORSAT.solve (equations (s.1.2.map Prod.fst)) <;>
      simp [record,SignedClique.tick,emit,h,ParityCore.tick,eq]

theorem emit_poly : ComputableInPolyTime emit Rs Es := by
  let ps := map (fst P N)
  let base := fst Rs Ps
  let pins := snd Rs Ps
  let price := pay_poly.comp (base.prod pins)
  let selected := selected_pins_poly.comp (base.prod pins)
  let ordinary := cons' (price.prod (selected.prod (const (encOut:=encOption Ls) none))) (const (encOut:=Es) [])
  let fallback := (pins_solver_poly.comp ps).ite (const (encOut:=Es) [])
    (ordinary.comp (id'.prod (core_poly.comp ps)))
  let cs := fst Rs Ls
  let ls := snd Rs Ls
  let cp := clique_pins_poly.comp ls
  let price2 := pay_poly.comp (cs.prod cp)
  let actual := selected_pins_poly.comp (cs.prod cp)
  let clique := cons' (price2.prod (actual.prod ((optionSome Ls).comp ls))) (const (encOut:=Es) [])
  have answer := optionElimWithInput (body:= fun (cs : Capacities) ls=>
    [(pay cs (cliquePins ls),(selectedPins cs (cliquePins ls),some ls))])
    (choose_poly.comp ps) fallback clique
  exact answer.of_enc_eq (fun cs=>by cases h : choose (cs.map Prod.fst) <;> simp [emit,h])

theorem record_poly : ComputableInPolyTime record S S := by
  let a := fst A Es
  let log := snd A Es
  have out := (SignedClique.tick_poly.comp a).prod (listAppend' (emit_poly.comp a.snd') log)
  exact out.of_enc_eq (fun s=>by rw [record_eq]; rfl)

private theorem iterate_account (cs : Capacities) (i : Nat) :
    (record^[i] ((0,cs),[])).1=SignedClique.tick^[i] (0,cs) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',record_account,ih,Function.iterate_succ_apply']

private theorem iterate_rows (cs : Capacities) (i : Nat) :
    (Rs (record^[i] ((0,cs),[])).1.2).length≤(Rs cs).length := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',record_account]
    exact (SignedClique.tick_encoding_le _).trans ih

theorem run_poly : ComputableInPolyTime run Rs S := by
  obtain ⟨c,d,bound⟩ := emit_poly.polyBounded_length.exists_le
  let cap (cs : Capacities) := (Rs cs).length*(c*((Rs cs).length+1)^d)+10*(Rs cs).length+15
  have size : PolyBounded (fun cs : Capacities=>(Rs cs).length) (fun cs=>(Rs cs).length) := .self
  have capPoly : PolyBounded (fun cs : Capacities=>(Rs cs).length) cap :=
    ((size.mul ((PolyBounded.const c).mul ((size.add (.const 1)).pow d))).add
      ((PolyBounded.const 10).mul size)).add (.const 15)
  have logBound (cs : Capacities) (i : Nat) :
      (Es (record^[i] ((0,cs),[])).2).length ≤ i*(c*((Rs cs).length+1)^d) := by
    induction i with
    | zero => simp [Es,length_encList]
    | succ i ih =>
      rw [Function.iterate_succ_apply',record_eq,encList_append,List.length_append,Nat.succ_mul]
      have rows := iterate_rows cs i
      have one := (bound (record^[i] ((0,cs),[])).1.2).trans
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right rows 1) d))
      change (Es (emit (record^[i] ((0,cs),[])).1.2)).length+(Es (record^[i] ((0,cs),[])).2).length ≤ i*(c*((Rs cs).length+1)^d)+c*((Rs cs).length+1)^d
      omega
  refine ComputableInPolyTime.iterate (count:=List.length) (init:=fun cs=>((0,cs),[])) (step:=record)
    (length_list R) (((const 0).prod id').prod (const [])) record_poly capPoly ?_
  intro cs i hi
  have n : cs.length≤(Rs cs).length := length_le_length_encList R cs
  have log := (logBound cs i).trans (Nat.mul_le_mul_right _ (hi.trans n))
  have acc : (A (record^[i] ((0,cs),[])).1).length ≤ storageCap (Rs cs).length := by
    rw [iterate_account]
    exact SignedClique.storage_reachable cs i
  rw [length_encPair]
  change 2*(A (record^[i] ((0,cs),[])).1).length+1+(Es (record^[i] ((0,cs),[])).2).length ≤ cap cs
  unfold cap storageCap at *
  omega

#print axioms emit_poly
#print axioms record_poly
#print axioms run_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.Invoice



