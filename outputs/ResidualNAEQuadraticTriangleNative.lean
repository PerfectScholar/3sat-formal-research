import ResidualNAEQuadraticTriangleClosure
import ResidualNAEQuadraticDominanceNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.TrianglePacking

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Budget (rounds)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
  (equations equations_poly)

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev O := encOption E
private abbrev T := encPair W (encPair W W)
private abbrev Ts := encList T
private abbrev Pin := encPair encKey B
private abbrev Ps := encList Pin

private theorem preferred_poly : ComputableInPolyTime Budget.preferred W B :=
  intBin_lt' (const 0) (snd encKey I)

private theorem edges_poly : ComputableInPolyTime edges T Ws := by
  let tail := snd W (encPair W W)
  exact cons' (fst W (encPair W W)) (cons' tail.fst' (cons' tail.snd' (const [])))

private theorem valid_poly : ComputableInPolyTime valid T B := by
  let p := fst W (encPair W W)
  let q := (snd W (encPair W W)).fst'
  let r := (snd W (encPair W W)).snd'
  let a := binary_lt' p.fst'.fst' p.fst'.snd'
  let b := binary_lt' p.fst'.snd' q.fst'.snd'
  let c := beq p.fst'.fst' q.fst'.fst'
  let d := beq p.fst'.snd' r.fst'.fst'
  let e := beq q.fst'.snd' r.fst'.snd'
  let pq := bool_xor.comp ((preferred_poly.comp p).prod (preferred_poly.comp q))
  let conflict := bool_not.comp (beq pq (preferred_poly.comp r))
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' a b) c) d) e) conflict

private theorem candidates_poly : ComputableInPolyTime candidates Ws Ts := by
  let K := encPair Ws (encPair W W)
  let es := fst Ws (encPair W W)
  let S := encPair K W
  let ctx := fst K W
  let p := ctx.snd'.fst'
  let q := ctx.snd'.snd'
  let r := snd K W
  have asTriangle : ComputableInPolyTime (fun x : (List Coupling × (Coupling × Coupling)) × Coupling =>
      (x.1.2.1,x.1.2.2,x.2)) S T := p.prod (q.prod r)
  have scan := filterWithInput (test := fun (x : List Coupling × (Coupling × Coupling)) w =>
    valid (x.2.1,x.2.2,w)) es (valid_poly.comp asTriangle)
  have third := mapWithInput (f := fun (x : List Coupling × (Coupling × Coupling)) w =>
    (x.2.1,x.2.2,w)) scan asTriangle
  let J := encPair Ws W
  have second := flatMapWithInput (f := fun (x : List Coupling × Coupling) q =>
    ((x.1.filter fun r => valid (x.2,q,r)).map fun r => (x.2,q,r))) (fst Ws W)
    (third.comp ((fst J W).fst'.prod ((fst J W).snd'.prod (snd J W))))
  exact flatMapWithInput (f := fun (es : List Coupling) p => es.flatMap (fun q =>
    (es.filter (fun r => valid (p,q,r))).map (fun r => (p,q,r)))) id' second

private theorem lead_poly : ComputableInPolyTime (fun p : List Triangle × Coupling => lead p.1 p.2)
    (encPair Ts W) (encOption T) := by
  let A := encPair Ts W
  have hit := contains (edges_poly.comp (snd A T)) (fst A T).snd'
  exact findWithInput (test := fun (p : List Triangle × Coupling) t => (edges t).contains p.2)
    (fst Ts W) hit

private theorem elected_poly :
    ComputableInPolyTime (fun p : List Triangle × Triangle => elected p.1 p.2) (encPair Ts T) B := by
  let A := encPair Ts T
  let context := fst A W
  have ballot := lead_poly.comp (context.fst'.prod (snd A W))
  have wanted := (optionSome T).comp context.snd'
  exact allWithInput (test := fun (p : List Triangle × Triangle) r => lead p.1 r == some p.2)
    (edges_poly.comp (snd Ts T)) (beq ballot wanted)

theorem selected_poly : ComputableInPolyTime selected Ws Ts := by
  let K := encPair Ws T
  have unique := eraseDupsByWithInput (r := fun (_ : List Coupling) (a b : Triangle) => a == b)
    candidates_poly (beq (fst K T).snd' (snd K T))
  have agree := filterWithInput (test := fun (ts : List Triangle) t => elected ts t) id' elected_poly
  exact agree.comp unique

private theorem penalty_poly : ComputableInPolyTime penalty W N :=
  binary_mul.comp ((const 2).prod (intBin_natAbs.comp (snd encKey I)))

private theorem min_poly {α : Type} {encoding : α ↪ List Bool} {x y : α → Nat}
    (a : ComputableInPolyTime x encoding N) (b : ComputableInPolyTime y encoding N) :
    ComputableInPolyTime (fun t => min (x t) (y t)) encoding N := by
  simpa only [Nat.min_def,Function.comp_def] using (binary_le.comp (a.prod b)).ite_decide a b

private theorem lane_poly : ComputableInPolyTime lane T N := by
  let tail := snd W (encPair W W)
  exact min_poly (penalty_poly.comp (fst W (encPair W W)))
    (min_poly (penalty_poly.comp tail.fst') (penalty_poly.comp tail.snd'))

private theorem baseline_poly : ComputableInPolyTime baseline Ts N :=
  binary_sum.comp (map lane_poly)

private theorem surcharge_poly :
    ComputableInPolyTime (fun p : List Triangle × Coupling => surcharge p.1 p.2) (encPair Ts W) N := by
  let K := encPair Ts W
  have laneHit := optionMapWithInput (f := fun (_ : List Triangle × Coupling) t => lane t)
    lead_poly (lane_poly.comp (snd K T))
  exact binary_sub' (penalty_poly.comp (snd Ts W)) (optionGetDWithInput laneHit (const 0))

private theorem pinsAt_poly : ComputableInPolyTime (fun p : (List Triangle × Int) × List Coupling =>
    pinsAt p.1.1 p.1.2 p.2) (encPair (encPair Ts I) Ws) Ps := by
  let A := encPair Ts I
  let J := encPair A Ws
  let ctx := (fst J W).fst'
  let r := snd J W
  let cost := intBin_natCast.comp (surcharge_poly.comp (ctx.fst'.prod r))
  let off := bool_not.comp (beq r.fst'.fst' r.fst'.snd')
  let big := intBin_lt' ctx.snd' cost
  have scan := filterWithInput (test := fun (p : (List Triangle × Int) × List Coupling) r =>
    mark p.1.1 p.1.2 r) (snd A Ws) (bool_and' off big)
  have emit := (fst encKey I).prod preferred_poly
  exact (map emit).comp scan

private theorem slack_poly :
    ComputableInPolyTime (fun p : Energy × List Triangle => slack p.1 p.2) (encPair E Ts) I := by
  let e := fst E Ts
  have floorCode : ComputableInPolyTime Budget.edgeFloor W I := by
    let w := snd encKey I
    let p := fst encKey I
    exact (beq p.fst' p.snd').ite w (intBin_neg.comp (intBin_natCast.comp (intBin_natAbs.comp w)))
  have floor := intBin_sum.comp ((map floorCode).comp e.snd')
  have base := intBin_natCast.comp (baseline_poly.comp (snd E Ts))
  exact intBin_sub' (intBin_sub' e.fst' floor) base

theorem step_poly : ComputableInPolyTime step E O := by
  let input := encPair E Ts
  let e := fst E Ts
  let ts := snd E Ts
  have made : ComputableInPolyTime (fun p : Energy × List Triangle => pinsAt p.2 (slack p.1 p.2) p.1.2)
      input Ps := pinsAt_poly.comp ((ts.prod slack_poly).prod e.snd')
  let energy := fst E Ps
  let list := snd E Ps
  have allowed := XORSAT.computableInPolyTime_solve.comp (equations_poly.comp list)
  have quotient := (optionSome E).comp Budget.contract_poly
  have otherwise := ((listIsEmpty' Pin).comp list).ite ((optionSome E).comp energy)
    (allowed.ite quotient (const none))
  have evaluated := (intBin_lt' slack_poly (const 0)).ite_decide (const none) (otherwise.comp (e.prod made))
  exact evaluated.comp (id'.prod (selected_poly.comp (snd I Ws)))

theorem pass_poly : ComputableInPolyTime pass O O := by
  have improve := optionElimWithInput (body := fun (_ : Option Energy) e => step e)
    id' (const none) (step_poly.comp (snd O E))
  have bound : ComputableInPolyTime (fun s : Option Energy => s.bind step) O O :=
    improve.of_enc_eq (fun s => by cases s <;> rfl)
  exact Dominance.pass_poly.comp bound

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

#print axioms selected_poly
#print axioms step_poly
#print axioms close_poly
#print axioms run_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.TrianglePacking
