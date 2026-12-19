import ResidualNAEQuadraticAlternatingStorage
import ResidualNAEQuadraticBudgetNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Alternating

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Budget (rounds)

set_option maxHeartbeats 1500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev O := encOption E
private abbrev C := encCNF

theorem rounds_poly : ComputableInPolyTime rounds E U := by
  let r := snd Ws W
  let row := cons' r.fst'.fst' (cons' r.fst'.snd' (const []))
  have emit := flatMapWithInput (f := fun (_ : List Coupling) r => [r.1.1,r.1.2])
    (id' (encIn := Ws)) row
  let K := encPair Ws N
  have live : ComputableInPolyTime liveNames Ws encCentres :=
    eraseDupsByWithInput (r := fun (_ : List Coupling) (x y : Nat) => x == y)
      emit (beq (fst K N).snd' (snd K N))
  exact unary_succ.comp ((length_list N).comp (live.comp (snd I Ws)))

theorem pass_poly : ComputableInPolyTime pass O O := by
  have step := optionElimWithInput (body := fun (_ : Option Energy) e => Budget.step e)
    id' (const none) (Budget.step_poly.comp (snd O E))
  have out := optionMapWithInput (f := fun (_ : Option Energy) e => Iteration.tick e)
    step (Iteration.tick_poly.comp (snd O E))
  exact out.of_enc_eq (fun s => by cases s <;> rfl)

theorem close_poly : ComputableInPolyTime close E O := by
  have start : ComputableInPolyTime Budget.normalize E E :=
    Budget.transport_poly.comp ((const []).prod id')
  exact ComputableInPolyTime.iterate (count := rounds) (init := fun e => some (Budget.normalize e))
    (step := pass) rounds_poly ((optionSome E).comp start) pass_poly cap_poly storage_reachable

theorem finish_poly : ComputableInPolyTime finish O (encOption B) := by
  have exit := optionElimWithInput (body := fun (_ : Option Energy) e => Iteration.terminal e)
    id' (const (some false)) (Iteration.terminal_poly.comp (snd O E))
  exact exit.of_enc_eq (fun s => by cases s <;> rfl)

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := by
  have run := finish_poly.comp close_poly
  have result := optionElimWithInput (body := fun (_ : CNF Nat) e => finish (close e))
    compile_poly (const none) (run.comp (snd C E))
  exact result.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms pass_poly
#print axioms close_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.Alternating
