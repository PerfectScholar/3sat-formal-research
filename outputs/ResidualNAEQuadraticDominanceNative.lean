import ResidualNAEQuadraticDominanceClosure
import ResidualNAEQuadraticAlternatingNative
import ResidualNAEQuadraticBudgetNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Dominance

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Budget (rounds)

set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev O := encOption E
private abbrev X := encPair N W
private abbrev Ns := encCentres
private abbrev T := encList (encPair N (encPair N B))

private theorem touches_poly :
    ComputableInPolyTime (fun p : Choice => touches p.1 p.2) X B := by
  let v := fst N W
  let key := (snd N W).fst'
  let distinct := bool_not.comp (beq key.fst' key.snd')
  exact bool_and' distinct (bool_or' (beq key.fst' v) (beq key.snd' v))

private theorem findAt_poly :
    ComputableInPolyTime (fun p : List Coupling × Nat => findAt p.1 p.2) (encPair Ws N) (encOption W) := by
  let A := encPair Ws N
  have near := filterWithInput (test := fun (p : List Coupling × Nat) r => touches p.2 r)
    (fst Ws N) (touches_poly.comp ((fst A W).snd'.prod (snd A W)))
  have coeff := intBin_natAbs.comp (snd encKey I)
  have total := binary_sum.comp ((map coeff).comp near)
  let magnitude := coeff.comp (snd N W)
  have compares := binary_le.comp ((fst N W).prod (binary_mul.comp ((const 2).prod magnitude)))
  exact findWith (test := fun p : Nat × Coupling => decide (p.1 ≤ 2*p.2.2.natAbs)) compares total near

private theorem live_poly : ComputableInPolyTime liveNames Ws Ns := by
  let r := snd Ws W
  have emit := flatMapWithInput (f := fun (_ : List Coupling) r => [r.1.1,r.1.2])
    (id' (encIn := Ws)) (cons' r.fst'.fst' (cons' r.fst'.snd' (const [])))
  let K := encPair Ws N
  exact eraseDupsByWithInput (r := fun (_ : List Coupling) (x y : Nat) => x == y)
    emit (beq (fst K N).snd' (snd K N))

theorem pick_poly : ComputableInPolyTime pick Ws (encOption X) := by
  let A := encPair Ws N
  let choice := (fst A W).snd'.prod (snd A W)
  have singleton := cons' choice (const [])
  have candidate := optionElimWithInput (body := fun (p : List Coupling × Nat) r => [(p.2,r)])
    findAt_poly (const []) singleton
  have typed : ComputableInPolyTime (fun p : List Coupling × Nat =>
      ((findAt p.1 p.2).map (fun r => (p.2,r))).toList) A (encList X) := by
    apply candidate.of_enc_eq
    intro p
    cases r : findAt p.1 p.2 <;> rfl
  have successes := flatMapWithInput (f := fun (es : List Coupling) v =>
    ((findAt es v).map (fun r => (v,r))).toList) live_poly typed
  have front := findWithInput (test := fun (_ : List Coupling) (_ : Choice) => true)
    successes (const true)
  apply front.of_enc_eq
  intro es
  have same (ns : List Nat) :
      (ns.flatMap fun v => ((findAt es v).map (fun r => (v,r))).toList).find? (fun _ => true) =
        ns.findSome? (fun v => (findAt es v).map (fun r => (v,r))) := by
    induction ns with
    | nil => rfl
    | cons v ns ih => cases h : findAt es v <;> simp [List.findSome?,h,ih]
  exact congrArg (encOption X) (same (liveNames es)).symm

private theorem substitution_poly : ComputableInPolyTime substitution X T := by
  let v := fst N W
  let r := snd N W
  let k := r.fst'
  let y := (beq k.fst' v).ite k.snd' k.fst'
  let bias := intBin_lt' (const 0) r.snd'
  exact cons' (v.prod (y.prod bias)) (const [])

theorem tick_poly : ComputableInPolyTime tick E E := by
  let e := fst E X
  let c := snd E X
  have build : ComputableInPolyTime (fun p : Energy × Choice => eliminate p.1 p.2) (encPair E X) E :=
    Budget.transport_poly.comp ((substitution_poly.comp c).prod e)
  have selected := pick_poly.comp (snd I Ws)
  have stepped := optionMapWithInput (f := fun (e : Energy) c => eliminate e c) selected build
  exact optionGetDWithInput stepped id'

theorem pass_poly : ComputableInPolyTime pass O O := by
  have pre := optionMapWithInput (f := fun (_ : Option Energy) e => tick e)
    id' (tick_poly.comp (snd O E))
  exact Alternating.pass_poly.comp pre

theorem close_poly : ComputableInPolyTime close E O := by
  have start : ComputableInPolyTime Budget.normalize E E :=
    Budget.transport_poly.comp ((const []).prod id')
  exact ComputableInPolyTime.iterate (count := rounds) (init := fun e => some (Budget.normalize e))
    (step := pass) Alternating.rounds_poly ((optionSome E).comp start) pass_poly Alternating.cap_poly
    (fun e i hi => Alternating.storage_from_resources e i hi _ (fun _ h => reachable_resources e i h))

theorem run_poly : ComputableInPolyTime run E (encOption B) :=
  Alternating.finish_poly.comp close_poly

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption B) := by
  have result := optionElimWithInput (body := fun (_ : CNF Nat) e => run e)
    compile_poly (const none) (run_poly.comp (snd encCNF E))
  exact result.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms pick_poly
#print axioms tick_poly
#print axioms close_poly
#print axioms run_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.Dominance
