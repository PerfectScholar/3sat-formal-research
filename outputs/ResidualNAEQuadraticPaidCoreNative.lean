import ResidualNAEQuadraticPaidCoreStorage
import ResidualNAEQuadraticPaidCoreClosure
import ResidualNAEQuadraticParityCoreSolverNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.PaidCore

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityCore (Pin Capacities Account encPin encPins encCapacity encCapacities encAccount)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Pins equations)
open Budget (rounds)

set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev P := encPin
private abbrev Ps := encPins
private abbrev Rs := encCapacities
private abbrev S := encAccount
private abbrev T := encTicket
private abbrev Ts := encTrail
private abbrev J := encRecorded
private abbrev E := encEnergy
private abbrev Ws := encList encCoupling
private abbrev O := encOption E
private abbrev Gs := encList Ps

private theorem quote_poly : ComputableInPolyTime quote Rs (encOption T) := by
  let ps := map (fst P N)
  let found := ParityCore.core_poly.comp ps
  let price := ParityCore.pay_poly.comp (id'.prod found)
  have accepted := (optionSome T).comp (price.prod found)
  exact (ParityCore.pins_solver_poly.comp ps).ite (const none) accepted

private theorem post_poly :
    ComputableInPolyTime (fun p : Account × Ticket => post p.1 p.2) (encPair S T) S := by
  let s := fst S T
  let t := snd S T
  let remaining := ParityCore.reduce_poly.comp ((t.snd'.prod t.fst').prod s.snd')
  exact (binary_add' s.fst' t.fst').prod remaining

private theorem next_poly : ComputableInPolyTime next J J := by
  let ready := quote_poly.comp (fst S Ts).snd'
  let state := fst J T
  let offer := snd J T
  let charged := post_poly.comp (state.fst'.prod offer)
  have built := optionElimWithInput (body := fun (s : Recorded) t => (post s.1 t,t::s.2))
    ready id' (charged.prod (cons' offer state.snd'))
  exact built.of_enc_eq (fun s => by cases h : quote s.1.2 <;> simp [next,h])

theorem record_poly : ComputableInPolyTime record Rs J :=
  ComputableInPolyTime.iterate (count := List.length) (init := fun cs => ((0,cs),[])) (step := next)
    (length_list encCapacity) (((const 0).prod id').prod (const [])) next_poly recordedCap_poly record_storage

private theorem invert_poly : ComputableInPolyTime invert P P :=
  (fst encKey B).prod (bool_not.comp (snd encKey B))

private theorem choose_poly :
    ComputableInPolyTime (fun p : Pins × Pin => choose p.1 p.2) (encPair Ps P) Ps :=
  cons' (invert_poly.comp (snd Ps P)) ParityCore.without_poly

private abbrev Context := (Pins × Pins) × Pin
private abbrev Ctx := encPair (encPair Ps Ps) P

private theorem agrees_poly : ComputableInPolyTime (fun p : Context × Pins =>
    agrees p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair Ctx Ps) B := by
  let K := encPair Ctx Ps
  let saved := fst K P
  let ctx := saved.fst'
  let first := choose_poly.comp (ctx.fst'.snd'.prod ctx.snd')
  let second := choose_poly.comp (saved.snd'.prod (snd K P))
  let ask := listAppend' (listAppend' first second) ctx.fst'.fst'
  exact anyWithInput (test := fun (p : Context × Pins) q =>
    Cslib.Complexity.XORSAT.solve (equations
      (choose p.1.1.2 p.1.2 ++ choose p.2 q ++ p.1.1.1))) (snd Ctx Ps)
    (ParityCore.pins_solver_poly.comp ask)

private theorem supports_poly : ComputableInPolyTime (fun p : (Pins × List Pins) × Pins =>
    supports p.1.1 p.1.2 p.2) (encPair (encPair Ps Gs) Ps) Ps := by
  let L := encPair Ps Gs
  let K := encPair L Ps
  let D := encPair K P
  let saved := fst K P
  let p := snd K P
  let whole := fst D Ps
  let other := snd D Ps
  let prefixData := whole.fst'.fst'.fst'.prod whole.fst'.snd'
  have evaluate : ComputableInPolyTime (fun pair : (((Pins × List Pins) × Pins) × Pin) × Pins =>
      agrees pair.1.1.1.1 pair.1.1.2 pair.1.2 pair.2) (encPair D Ps) B :=
    agrees_poly.comp ((prefixData.prod whole.snd').prod other)
  have scan := allWithInput (test := fun (p : ((Pins × List Pins) × Pins) × Pin) other =>
    agrees p.1.1.1 p.1.2 p.2 other) saved.fst'.snd' evaluate
  exact filterWithInput
    (test := fun (p : (Pins × List Pins) × Pins) p' => p.1.2.all (agrees p.1.1 p.2 p'))
    (snd L Ps) scan

private abbrev Offer := encPair Ps Ps
private abbrev Offers := encList Offer

private theorem offers_poly : ComputableInPolyTime (fun p : Pins × List Pins => offers p.1 p.2)
    (encPair Ps Gs) Offers := by
  let D := encPair (encPair Ps Gs) Ps
  have pick := supports_poly
  exact mapWithInput (f := fun (p : Pins × List Pins) ps => (ps,supports p.1 p.2 ps))
    (snd Ps Gs) ((snd (encPair Ps Gs) Ps).prod pick)

private theorem extract_poly : ComputableInPolyTime extract Offer Ps := by
  let row := fst Ps Ps
  let keep := snd Ps Ps
  have rest := filterWithInput (test := fun (p : Pins × Pins) q => !(p.2.contains q)) row
    (bool_not.comp (contains (fst Offer P).snd' (snd Offer P)))
  have chosen := invert_poly.comp (listHeadDWithInput keep (const ((0,0),false)))
  exact (beq ((length_list P).comp keep) (const 1)).ite (cons' chosen rest) rest

private theorem learn_poly : ComputableInPolyTime (fun p : Pins × List Pins => learn p.1 p.2)
    (encPair Ps Gs) (encOption Ps) := by
  have missing := anyWithInput (test := fun (_ : List (Pins × Pins)) p => p.2.isEmpty)
    (id' (encIn := Offers)) ((listIsEmpty' P).comp (snd Offers Offer).snd')
  have all := flatMapWithInput (f := fun (_ : List (Pins × Pins)) p => extract p)
    (id' (encIn := Offers)) (extract_poly.comp (snd Offers Offer))
  exact (missing.ite (const none) ((optionSome Ps).comp all)).comp offers_poly

private abbrev Snapshot := Energy × Recorded
private abbrev D := encPair E J

private def marginAt (p : Snapshot) : Int := ParityCore.remainingSlack p.1 p.2.1

private def baseAt (p : Snapshot) : Pins := ParityCore.pinsAt (marginAt p) p.2.1.2

private def groupsAt (p : Snapshot) : List Pins := (tight (marginAt p) p.2.2).map Prod.snd

private theorem margin_poly : ComputableInPolyTime marginAt D I :=
  ParityCore.slack_poly.comp ((fst E J).prod (snd E J).fst')

private theorem base_poly : ComputableInPolyTime baseAt D Ps :=
  ParityCore.pinsAt_poly.comp (margin_poly.prod (snd E J).fst'.snd')

private theorem groups_poly : ComputableInPolyTime groupsAt D Gs := by
  let Itt := encPair I Ts
  let gap := (fst Itt T).fst'
  let price := intBin_natCast.comp (snd Itt T).fst'
  have active := filterWithInput (test := fun (p : Int × Trail) t => decide (p.1 < (t.1 : Int)))
    (snd I Ts) (intBin_lt' gap price)
  exact (map (snd N Ps)).comp (active.comp (margin_poly.prod (snd E J).snd'))

private theorem feedback_poly : ComputableInPolyTime feedback E (encOption Ps) := by
  have learned : ComputableInPolyTime (fun p : Snapshot => learn (baseAt p) (groupsAt p)) D (encOption Ps) :=
    learn_poly.comp (base_poly.prod groups_poly)
  have join : ComputableInPolyTime (fun p : Snapshot × Pins => baseAt p.1 ++ p.2) (encPair D Ps) Ps :=
    listAppend' (base_poly.comp (fst D Ps)) (snd D Ps)
  have finish := optionMapWithInput (f := fun (p : Snapshot) extra => baseAt p ++ extra) learned join
  have start : ComputableInPolyTime (fun e : Energy => record (ParityCore.initial e.2)) E J :=
    record_poly.comp (ParityCore.initial_poly.comp (snd I Ws))
  have run := finish.comp (id'.prod start)
  exact run.of_enc_eq (fun _ => rfl)

theorem step_poly : ComputableInPolyTime step E O := by
  let energy := fst E Ps
  let ps := snd E Ps
  have allowed := ParityCore.pins_solver_poly.comp ps
  have merged := (optionSome E).comp Budget.contract_poly
  have after := ((listIsEmpty' P).comp ps).ite ((optionSome E).comp energy)
    (allowed.ite merged (const none))
  have evaluated := optionElimWithInput (body := fun e ps => select e (some ps))
    feedback_poly (const none) after
  exact evaluated.of_enc_eq (fun e => by cases h : feedback e <;> simp [step,h,select])

private theorem pass_poly : ComputableInPolyTime pass O O := by
  have prepare := optionElimWithInput (body := fun (_ : Option Energy) e => step e)
    id' (const none) (step_poly.comp (snd O E))
  have ready : ComputableInPolyTime (fun s : Option Energy => s.bind step) O O :=
    prepare.of_enc_eq (fun s => by cases s <;> rfl)
  exact ParityCore.pass_poly.comp ready

theorem close_poly : ComputableInPolyTime close E O := by
  have init : ComputableInPolyTime Budget.normalize E E :=
    Budget.transport_poly.comp ((const []).prod id')
  exact ComputableInPolyTime.iterate (count := rounds) (init := fun e => some (Budget.normalize e))
    (step := pass) Alternating.rounds_poly ((optionSome E).comp init) pass_poly Alternating.cap_poly
    (fun e i hi => Alternating.storage_from_resources e i hi _ (fun _ h => reachable_resources e i h))

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption B) := by
  have run : ComputableInPolyTime run E (encOption B) := Alternating.finish_poly.comp close_poly
  have result := optionElimWithInput (body := fun (_ : CNF Nat) e => PaidCore.run e)
    compile_poly (const none) (run.comp (snd encCNF E))
  exact result.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms record_poly
#print axioms step_poly
#print axioms close_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.PaidCore
