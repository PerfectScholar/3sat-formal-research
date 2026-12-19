import ResidualNAEQuadraticBudgetStorage
import ResidualNAEQuadraticIterationNative
import ResidualCNFParityEliminationContractionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Budget

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
  (Pins Table equations equations_poly table_poly lookup_poly)

set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev C := encCNF
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev O := encOption E
private abbrev Ns := encCentres
private abbrev Tm := encTerm
private abbrev Ts := encTerms
private abbrev Pin := encPair encKey B
private abbrev Ps := encList Pin
private abbrev T := encList (encPair N (encPair N B))

private theorem edgeFloor_poly : ComputableInPolyTime edgeFloor W I := by
  let ends := fst encKey I
  let w := snd encKey I
  let magnitude := intBin_natCast.comp (intBin_natAbs.comp w)
  exact (beq ends.fst' ends.snd').ite w (intBin_neg.comp magnitude)

theorem floor_poly : ComputableInPolyTime floor Ws I :=
  intBin_sum.comp (map edgeFloor_poly)

private theorem preferred_poly : ComputableInPolyTime preferred W B :=
  intBin_lt' (const 0) (snd encKey I)

private theorem tightAt_poly :
    ComputableInPolyTime (fun p : Int × Coupling => tightAt p.1 p.2) (encPair I W) B := by
  let r := snd I W
  let off := bool_not.comp (beq r.fst'.fst' r.fst'.snd')
  let magnitude := intBin_natCast.comp (intBin_natAbs.comp r.snd')
  exact bool_and' off (intBin_lt' (fst I W) (intBin_mul' (const 2) magnitude))

theorem pins_poly : ComputableInPolyTime pins E Ps := by
  let es := snd I Ws
  let slack := intBin_sub' (fst I Ws) (floor_poly.comp es)
  have scan := filterWithInput (test := fun (p : Int × List Coupling) r => tightAt p.1 r)
    (snd I Ws) (tightAt_poly.comp ((fst (encPair I Ws) W).fst'.prod (snd (encPair I Ws) W)))
  have emit : ComputableInPolyTime (fun r : Coupling => (r.1,preferred r)) W Pin :=
    (fst encKey I).prod preferred_poly
  exact (map emit).comp (scan.comp (slack.prod es))

private theorem moved_poly :
    ComputableInPolyTime (fun p : Table × Coupling => moved p.1 p.2) (encPair T W) Tm := by
  let r := snd T W
  let x := lookup_poly.comp ((fst T W).prod r.fst'.fst')
  let y := lookup_poly.comp ((fst T W).prod r.fst'.snd')
  let support := edgeSupport_poly.comp (x.fst'.prod y.fst')
  let same := bool_not.comp (bool_xor.comp (x.snd'.prod y.snd'))
  exact support.prod (same.ite r.snd' (intBin_neg.comp r.snd'))

private theorem pairs_poly : ComputableInPolyTime Iteration.pairs Ts Ws := by
  let support := fst Ns I
  let read (i : Nat) := listGetDWithInput support (const (encOut := U) i) (0 : Nat)
  have coupling : ComputableInPolyTime Iteration.couplingOf Tm W :=
    ((read 0).prod (read 1)).prod (snd Ns I)
  have pairTest := beq ((length_list N).comp support) (const 2)
  exact (map coupling).comp (filter pairTest)

private theorem install_poly :
    ComputableInPolyTime (fun p : Int × Terms => install p.1 p.2) (encPair I Ts) E := by
  let terms := snd I Ts
  let shift := weightAt_poly.comp (terms.prod (const []))
  exact (intBin_sub' (fst I Ts) shift).prod (pairs_poly.comp terms)

theorem transport_poly :
    ComputableInPolyTime (fun p : Table × Energy => transport p.1 p.2) (encPair T E) E := by
  let A := encPair T E
  let energy := snd T E
  have records := mapWithInput (f := fun (p : Table × Energy) r => moved p.1 r)
    energy.snd' (moved_poly.comp ((fst A W).fst'.prod (snd A W)))
  exact install_poly.comp (energy.fst'.prod (aggregate_poly.comp records))

private theorem normalize_poly : ComputableInPolyTime normalize E E :=
  transport_poly.comp ((const []).prod id')

private theorem liveNames_poly : ComputableInPolyTime liveNames Ws Ns := by
  let e := snd Ws W
  let row := cons' e.fst'.fst' (cons' e.fst'.snd' (const []))
  have emit := flatMapWithInput (f := fun (_ : List Coupling) e => [e.1.1,e.1.2])
    (id' (encIn := Ws)) row
  let K := encPair Ws N
  exact eraseDupsByWithInput (r := fun (_ : List Coupling) (x y : Nat) => x == y)
    emit (beq (fst K N).snd' (snd K N))

theorem contract_poly :
    ComputableInPolyTime (fun p : Energy × Pins => contract p.1 p.2) (encPair E Ps) E := by
  let energy := fst E Ps
  let names := liveNames_poly.comp energy.snd'
  let dispatch := table_poly.comp (names.prod (snd E Ps))
  exact transport_poly.comp (dispatch.prod energy)

theorem step_poly : ComputableInPolyTime step E O := by
  let energy := fst E Ps
  let ps := snd E Ps
  have compatible := XORSAT.computableInPolyTime_solve.comp (equations_poly.comp ps)
  have packed := (optionSome E).comp contract_poly
  have nonempty := compatible.ite packed (const none)
  have branch := ((listIsEmpty' Pin).comp ps).ite ((optionSome E).comp energy) nonempty
  have normal := branch.comp (id'.prod pins_poly)
  let below := intBin_lt' (fst I Ws) (floor_poly.comp (snd I Ws))
  apply (below.ite (const none) normal).of_enc_eq
  intro e
  unfold step
  by_cases low : e.1 < floor e.2
  · simp [low]
  · cases h : pins e with
    | nil => simp [Function.comp_def,low,h]
    | cons p rest =>
      cases sat : XORSAT.solve (equations (p :: rest)) <;> simp [Function.comp_def,low,h,sat]

private theorem sweep_poly : ComputableInPolyTime sweep O O := by
  have run := optionElimWithInput (body := fun (_ : Option Energy) e => step e)
    id' (const none) (step_poly.comp (snd O E))
  exact run.of_enc_eq (fun s => by cases s <;> rfl)

private theorem rounds_poly : ComputableInPolyTime rounds E U :=
  unary_succ.comp ((length_list N).comp (liveNames_poly.comp (snd I Ws)))

theorem close_poly : ComputableInPolyTime close E O :=
  ComputableInPolyTime.iterate (count := rounds) (init := fun e => some (normalize e))
    (step := sweep) rounds_poly ((optionSome E).comp normalize_poly) sweep_poly
    cap_poly (fun e i _ => storage_all e i)

private theorem finish_poly : ComputableInPolyTime finish O (encOption B) := by
  have run := Iteration.terminal_poly.comp Iteration.close_poly
  have exit := optionElimWithInput (body := fun (_ : Option Energy) e => Iteration.solveEnergy e)
    id' (const (some false)) (run.comp (snd O E))
  exact exit.of_enc_eq (fun s => by cases s <;> rfl)

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := by
  have run := finish_poly.comp close_poly
  have result := optionElimWithInput (body := fun (_ : CNF Nat) e => finish (close e))
    compile_poly (const none) (run.comp (snd C E))
  exact result.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms pins_poly
#print axioms transport_poly
#print axioms step_poly
#print axioms close_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.Budget
