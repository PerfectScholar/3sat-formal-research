import ResidualNAEQuadraticParityCoreNative
import ResidualNAEQuadraticParityCoreClosure
import ResidualNAEQuadraticTriangleNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Budget (rounds)

set_option maxHeartbeats 1750000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev O := encOption E
private abbrev Ps := encPins
private abbrev R := encCapacity
private abbrev Rs := encCapacities
private abbrev S := encAccount

theorem slack_poly :
    ComputableInPolyTime (fun p : Energy × Account => remainingSlack p.1 p.2) (encPair E S) I := by
  let e := fst E S
  let floor := Budget.floor_poly.comp e.snd'
  let paid := intBin_natCast.comp (snd E S).fst'
  exact intBin_sub' (intBin_sub' e.fst' floor) paid

theorem pinsAt_poly :
    ComputableInPolyTime (fun p : Int × Capacities => pinsAt p.1 p.2) (encPair I Rs) Ps := by
  let J := encPair I Rs
  let row := snd J R
  let cap := intBin_natCast.comp row.snd'
  let test := intBin_lt' (fst J R).fst' cap
  have keep := filterWithInput (test := fun (p : Int × Capacities) r => decide (p.1 < (r.2 : Int)))
    (snd I Rs) test
  exact (map (fst encPin N)).comp keep

theorem step_poly : ComputableInPolyTime step E O := by
  let A := encPair E S
  let e := fst E S
  let s := snd E S
  have prepared := pinsAt_poly.comp (slack_poly.prod s.snd')
  let energy := fst E Ps
  let ps := snd E Ps
  have allowed := pins_solver_poly.comp ps
  have merged := (optionSome E).comp Budget.contract_poly
  have branch := ((listIsEmpty' encPin).comp ps).ite ((optionSome E).comp energy)
    (allowed.ite merged (const none))
  have evaluate := (intBin_lt' slack_poly (const 0)).ite_decide (const none)
    (branch.comp (e.prod prepared))
  have invoice : ComputableInPolyTime account E S := assess_poly.comp (initial_poly.comp (snd I Ws))
  exact evaluate.comp (id'.prod invoice)

theorem pass_poly : ComputableInPolyTime pass O O := by
  have prepare := optionElimWithInput (body := fun (_ : Option Energy) e => step e)
    id' (const none) (step_poly.comp (snd O E))
  have ready : ComputableInPolyTime (fun s : Option Energy => s.bind step) O O :=
    prepare.of_enc_eq (fun s => by cases s <;> rfl)
  exact TrianglePacking.pass_poly.comp ready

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

#print axioms step_poly
#print axioms close_poly
#print axioms run_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore
