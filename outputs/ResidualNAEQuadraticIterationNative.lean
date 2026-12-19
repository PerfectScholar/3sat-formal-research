import ResidualNAEQuadraticIterationStorage
import ResidualNAEQuadraticBatchDiscoverNative
import ResidualProbeSharedSeedPairPendantNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Iteration

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pendant (alternatives alternatives_poly)

set_option maxHeartbeats 1400000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev C := encCNF
private abbrev Ns := encCentres
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev T := encTerm
private abbrev Ts := encTerms
private abbrev R := encPair Ns E

private theorem couplingOf_poly : ComputableInPolyTime couplingOf T W := by
  let support := fst Ns I
  let read (i : Nat) := listGetDWithInput support (const (encOut := U) i) (0 : Nat)
  exact ((read 0).prod (read 1)).prod (snd Ns I)

private theorem pairs_poly : ComputableInPolyTime pairs Ts Ws := by
  have pairTest := beq ((length_list N).comp (fst Ns I)) (const 2)
  exact (map couplingOf_poly).comp (filter pairTest)

private theorem resume_poly : ComputableInPolyTime (fun p : Int × Terms => resume p.1 p.2)
    (encPair I Ts) E := by
  let t := fst I Ts
  let ts := snd I Ts
  let budget := intBin_mul' (const 8) t
  let constantTerm := weightAt_poly.comp (ts.prod (const []))
  exact (intBin_sub' budget constantTerm).prod (pairs_poly.comp ts)

theorem advance_poly : ComputableInPolyTime advance E (encOption R) := by
  let K := encPair E Ns
  let e := fst E Ns
  let cs := snd E Ns
  have prepared : ComputableInPolyTime (fun p : Energy × Centres => (p.2,p.1.2)) K (encPair Ns Ws) :=
    cs.prod e.snd'
  have batch : ComputableInPolyTime (fun p : Energy × Centres => batchReduce (p.2,p.1.2))
      K (encOption Ts) := batchReduce_poly.comp prepared
  let data := fst K Ts
  let ts := snd K Ts
  have ready : ComputableInPolyTime (fun p : (Energy × Centres) × Terms => (p.1.1.1,p.2))
      (encPair K Ts) (encPair I Ts) := data.fst'.fst'.prod ts
  have replacement := resume_poly.comp ready
  have packed := data.snd'.prod replacement
  have rebuild : ComputableInPolyTime (fun p : (Energy × Centres) × Terms => (p.1.2,resume p.1.1.1 p.2))
      (encPair K Ts) R := by
    simpa only [Function.comp_def] using packed
  have mapped := optionMapWithInput (f := fun (p : Energy × Centres) ts => (p.2,resume p.1.1 ts))
    batch rebuild
  have assembled : ComputableInPolyTime (fun p : Energy × Centres =>
      (batchReduce (p.2,p.1.2)).map (fun ts => (p.2,resume p.1.1 ts))) K (encOption R) := by
    simpa only [Function.comp_def] using mapped
  have select : ComputableInPolyTime (fun e : Energy => pickCentres e.2) E (encOption Ns) :=
    pickCentres_poly.comp (snd I Ws)
  have iterateOne := optionElimWithInput (body := fun (e : Energy) (cs : Centres) =>
    (batchReduce (cs,e.2)).map (fun ts => (cs,resume e.1 ts))) select (const (encOut := encOption R) none) assembled
  apply iterateOne.of_enc_eq
  intro e
  cases h : pickCentres e.2 with
  | none => simp [advance,h]
  | some cs =>
    simp [advance,h]
    cases batchReduce (cs,e.2) <;> rfl

theorem tick_poly : ComputableInPolyTime tick E E := by
  have project := optionMapWithInput (f := fun (_ : Energy) (r : Round) => r.2)
    advance_poly ((snd E R).snd')
  exact optionGetDWithInput project id'

private theorem liveNames_poly : ComputableInPolyTime liveNames Ws Ns := by
  let e := snd Ws W
  let row := cons' e.fst'.fst' (cons' e.fst'.snd' (const []))
  have namesCode := flatMapWithInput (f := fun (_ : List Coupling) e => [e.1.1,e.1.2])
    (id' (encIn := Ws)) row
  let K := encPair Ws N
  exact eraseDupsByWithInput (r := fun (_ : List Coupling) (x y : Nat) => x == y)
    namesCode (beq (fst K N).snd' (snd K N))

private theorem fuel_poly : ComputableInPolyTime fuel E U :=
  (length_list N).comp (liveNames_poly.comp (snd I Ws))

theorem close_poly : ComputableInPolyTime close E E :=
  ComputableInPolyTime.iterate (count := fuel) (init := id) (step := tick)
    fuel_poly id' tick_poly storageCap_poly storage_reachable

theorem evalInteger_poly :
    ComputableInPolyTime (fun p : List Coupling × List Nat => evalInteger p.1 p.2.contains)
      (encPair Ws Ns) I := by
  let J := encPair Ws Ns
  let chosen := (fst J W).snd'
  let r := snd J W
  let signs := beq (contains chosen r.fst'.fst') (contains chosen r.fst'.snd')
  let score := signs.ite r.snd' (intBin_neg.comp r.snd')
  have emitted := mapWithInput (f := fun (p : List Coupling × List Nat) (e : Coupling) =>
    intSpin (p.2.contains e.1.1 == p.2.contains e.1.2) e.2) (fst Ws Ns) score
  exact intBin_sum.comp emitted

theorem terminal_within_poly (limit : Nat) : ComputableInPolyTime (terminalWithin limit) E (encOption B) := by
  let K := encPair E Ns
  let e := fst E Ns
  let choices := (alternatives_poly limit).comp (liveNames_poly.comp (snd I Ws))
  have score : ComputableInPolyTime (fun p : Energy × List Nat => evalInteger p.1.2 p.2.contains) K I :=
    evalInteger_poly.comp (e.snd'.prod (snd E Ns))
  have test := intBin_le' score e.fst'
  have checked := anyWithInput (test := fun (e : Energy) (ns : List Nat) => decide (evalInteger e.2 ns.contains ≤ e.1))
    choices test
  let small := unary_le.comp (fuel_poly.prod (const limit))
  exact small.ite_decide ((optionSome B).comp checked) (const none)

theorem terminal_poly : ComputableInPolyTime terminal E (encOption B) := terminal_within_poly 4

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := by
  have run := terminal_poly.comp close_poly
  have result := optionElimWithInput (body := fun (_ : CNF Nat) e => solveEnergy e)
    compile_poly (const none) (run.comp (snd C E))
  exact result.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms advance_poly
#print axioms close_poly
#print axioms terminal_within_poly
#print axioms terminal_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.Iteration
