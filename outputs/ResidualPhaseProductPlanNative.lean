import ResidualPhaseProductPlanDecision
import ResidualPhaseProductZoneNative

namespace CanonicalResidual.ProjectionWidth.ProductPlan

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Unate (Phases)
open SharedProduct (Prepared short)
open ProductZone (Entry Board board chooseAnswer solvable)
open ConsequenceClosure (signedNames)

private abbrev F := Unate.encPhases
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev D := encPair encCNF F
private abbrev V := encList encNat
private abbrev E := encPair V F
private abbrev B := encList E
private abbrev A := encOption encBool
private abbrev K := encPair E R
private abbrev Record := encPair K A
private abbrev T := encList Record
private abbrev S := encPair B T

set_option maxHeartbeats 900000

private theorem signedNames_poly : ComputableInPolyTime signedNames V R := by
  let number := snd V encNat
  have first := number.prod (const (encOut := encBool) false)
  have second := number.prod (const (encOut := encBool) true)
  exact flatMapWithInput (f := fun (_ : List Nat) v => [(v,false),(v,true)]) id'
    (cons' first (cons' second (const [])))

private theorem pins_poly : ComputableInPolyTime (fun q : Entry × Clause Nat => pins q.1 q.2) K R := by
  have alphabet := signedNames_poly.comp (fst E R).fst'
  have selected := filterWithInput (test := fun (q : Entry × Clause Nat) l => q.2.contains l) alphabet
    (contains (fst K L).snd' (snd K L))
  exact (AutarkyProfile.dedup_poly L).comp selected

private theorem requests_poly :
    ComputableInPolyTime (fun q : Board × Clause Nat => requests q.1 q.2) (encPair B R) (encList K) := by
  let P := encPair B R
  let e := snd P E
  let r := (fst P E).snd'
  have selected := mapWithInput (f := fun (q : Board × Clause Nat) e => (e,pins e q.2))
    ProductZone.affected_poly (e.prod (pins_poly.comp (e.prod r)))
  exact (Unate.consistent_poly.comp (snd B R)).ite selected (const [])

theorem schedule_poly :
    ComputableInPolyTime (fun q : Board × CNF Nat => schedule q.1 q.2)
      (encPair B encCNF) (encList K) := by
  let P := encPair B encCNF
  have all := flatMapWithInput (f := fun (q : Board × CNF Nat) r => requests q.1 r) (snd B encCNF)
    (requests_poly.comp ((fst P R).fst'.prod (snd P R)))
  exact (AutarkyProfile.dedup_poly K).comp all

private theorem trial_poly : ComputableInPolyTime trial K A :=
  SharedProduct.probe_poly.comp ((fst E R).snd'.prod (snd E R))

theorem solveKeys_poly : ComputableInPolyTime solveKeys (encList K) T :=
  map (id'.prod trial_poly)

theorem stage_poly : ComputableInPolyTime (fun q : Board × CNF Nat => stage q.1 q.2) (encPair B encCNF) S :=
  (fst B encCNF).prod (solveKeys_poly.comp schedule_poly)

private theorem subsetCheck_poly :
    ComputableInPolyTime (fun q : Clause Nat × Clause Nat => subsetCheck q.1 q.2) (encPair R R) encBool := by
  let P := encPair R R
  exact allWithInput (test := fun (q : Clause Nat × Clause Nat) l => q.2.contains l)
    (fst R R) (contains (fst P L).snd' (snd P L))

private theorem coversYes_poly :
    ComputableInPolyTime (fun q : Key × (Key × Option Bool) => coversYes q.1 q.2)
      (encPair K Record) encBool := by
  let subject := fst K Record
  let found := snd K Record
  have same := beq found.fst'.fst' subject.fst'
  have yes := beq found.snd' (const (some true))
  have subset := subsetCheck_poly.comp (found.fst'.snd'.prod subject.snd')
  exact bool_and' (bool_and' same yes) subset

private theorem coversNo_poly :
    ComputableInPolyTime (fun q : Key × (Key × Option Bool) => coversNo q.1 q.2)
      (encPair K Record) encBool := by
  let subject := fst K Record
  let found := snd K Record
  have same := beq found.fst'.fst' subject.fst'
  have no := beq found.snd' (const (some false))
  have subset := subsetCheck_poly.comp (subject.snd'.prod found.fst'.snd')
  exact bool_and' (bool_and' same no) subset

theorem reuse_poly :
    ComputableInPolyTime (fun q : Table × Key => reuse q.1 q.2) (encPair T K) A := by
  let P := encPair T K
  let entry := (fst P Record).snd'.prod (snd P Record)
  have yes := anyWithInput (test := fun (q : Table × Key) x => coversYes q.2 x)
    (fst T K) (coversYes_poly.comp entry)
  have no := anyWithInput (test := fun (q : Table × Key) x => coversNo q.2 x)
    (fst T K) (coversNo_poly.comp entry)
  exact yes.ite (const (some true)) (no.ite (const (some false)) (const none))

private theorem answers_poly :
    ComputableInPolyTime (fun q : Scan × Clause Nat => answers q.1 q.2) (encPair S R) (encList A) := by
  let P := encPair S R
  let s := fst S R
  let r := snd S R
  have select := requests_poly.comp (s.fst'.prod r)
  exact mapWithInput (f := fun (q : Scan × Clause Nat) k => reuse q.1.2 k)
    select (reuse_poly.comp ((fst P K).fst'.snd'.prod (snd P K)))

private theorem chooseAnswer_poly (b : Bool) :
    ComputableInPolyTime (chooseAnswer b) (encList A) A :=
  (contains id' (const (some b))).ite (const (some b))
    ((contains id' (const (none : Option Bool))).ite (const none) (const (some (!b))))

private theorem probe_poly :
    ComputableInPolyTime (fun q : Scan × Clause Nat => probe q.1 q.2) (encPair S R) A :=
  (Unate.consistent_poly.comp (snd S R)).ite ((chooseAnswer_poly true).comp answers_poly) (const (some true))

theorem classify_poly :
    ComputableInPolyTime (fun q : Scan × CNF Nat => classify q.1 q.2) (encPair S encCNF) A := by
  let P := encPair S encCNF
  have selected := mapWithInput (f := fun (q : Scan × CNF Nat) r => probe q.1 r)
    (snd S encCNF) (probe_poly.comp ((fst P R).fst'.prod (snd P R)))
  exact (chooseAnswer_poly false).comp selected

theorem run_poly : ComputableInPolyTime run D A := by
  have input : ComputableInPolyTime (fun d : Prepared => (board d,d.2.2)) D (encPair B encCNF) :=
    ProductZone.board_poly.prod (snd encCNF F).snd'
  have solve := classify_poly.comp (stage_poly.prod (snd B encCNF))
  exact (solve.comp input).of_enc_eq (fun _ => rfl)

private theorem binary_poly : ComputableInPolyTime Mixed.binary F encBool := by
  let small := computableInPolyTime_all_length_le 2
  exact bool_and' (small.comp (fst encCNF encCNF)) (small.comp (snd encCNF encCNF))

private theorem prepareInput_poly :
    ComputableInPolyTime (fun p : Phases => SharedProduct.prepare (Implicate.pair p)) F D :=
  SharedProduct.prepare_poly.comp Implicate.pair_poly

theorem recognize_poly : ComputableInPolyTime recognize F A :=
  binary_poly.ite (ProductZone.solvable_poly.ite (run_poly.comp prepareInput_poly) (const (some true))) (const none)

private theorem emit_poly : ComputableInPolyTime emit D (encOption encCNF) := by
  have shortPoly : ComputableInPolyTime short D encCNF := listAppend' (fst encCNF F) (snd encCNF F).fst'
  exact (beq run_poly (const (some true))).ite ((optionSome encCNF).comp shortPoly) (const none)

theorem summarize_poly : ComputableInPolyTime summarize F (encOption encCNF) :=
  binary_poly.ite (ProductZone.solvable_poly.ite (emit_poly.comp prepareInput_poly) (const (some [[]]))) (const none)

end CanonicalResidual.ProjectionWidth.ProductPlan

#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.stage_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.reuse_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.run_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.recognize_poly
#print axioms CanonicalResidual.ProjectionWidth.ProductPlan.summarize_poly
