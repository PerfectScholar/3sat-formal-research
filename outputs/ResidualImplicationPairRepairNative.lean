import ResidualImplicationPairRepair
import ResidualImplicationWitnessRepairNative

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardImplicationTable (Oracle encOracle)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 5300
set_option maxHeartbeats 1200000

attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev W := encList N
private abbrev O := encOracle
private abbrev P := encPair C C
private abbrev G := encPair (encPair C W) O
private abbrev S := encPair G W
private abbrev LL := encPair L L
private abbrev M := encPair S L
private abbrev A := encPair S LL
private abbrev K := encPair (encPair C W) W
private abbrev ORow := encOption R
private abbrev E := encPair (encPair O R) L
private abbrev U := encPair (encPair (encPair O R) W) N
private abbrev Q := encPair S R
private abbrev D := encPair M ORow

theorem reaches_poly : ComputableInPolyTime
    (fun x : (Oracle × Clause Nat) × Literal Nat => reaches x.1.1 x.1.2 x.2) E B := by
  let ctx := fst E L
  let fromSeed := GuardImplicationTable.precedes_poly.comp (ctx.fst'.fst'.prod ((snd E L).prod ctx.snd'))
  exact anyWithInput
    (test := fun (x : (Oracle × Clause Nat) × Literal Nat) l =>
      GuardImplicationTable.precedes x.1.1 l x.2)
    (fst (encPair O R) L).snd' fromSeed

attribute [local irreducible] reaches in
theorem reviseAll_poly : ComputableInPolyTime
    (fun x : ((Oracle × Clause Nat) × Word) × Nat => reviseAll x.1.1.1 x.1.1.2 x.1.2.contains x.2)
    U B := by
  let ctx := fst (encPair (encPair O R) W) N
  let name := snd (encPair (encPair O R) W) N
  let flag (b : Bool) := reaches_poly.comp (ctx.fst'.prod (name.prod (const b)))
  exact ite' (flag true) (const true) (ite' (flag false) (const false) (contains ctx.snd' name))

private theorem pins_poly : ComputableInPolyTime (fun x : Pair => [x.1,x.2]) LL R :=
  cons' (fst L L) (cons' (snd L L) (const (encOut := R) []))

attribute [local irreducible] reviseAll in
theorem movePair_poly : ComputableInPolyTime (fun x : (Plan × Word) × Pair => movePair x.1.1 x.1.2 x.2) A W := by
  let ctx := (fst A N).fst'
  let pins := pins_poly.comp (fst A N).snd'
  let args := ((ctx.fst'.snd'.prod pins).prod ctx.snd').prod (snd A N)
  exact filterWithInput (test := fun (x : (Plan × Word) × Pair) v =>
    reviseAll x.1.1.2 [x.2.1,x.2.2] x.1.2.contains v)
    (fst S LL).fst'.fst'.snd' (reviseAll_poly.comp args)

attribute [local irreducible] movePair keeps ProjectedPins.Shared.check in
theorem pairLegal_poly : ComputableInPolyTime (fun x : (Plan × Word) × Pair => pairLegal x.1.1 x.1.2 x.2) A B := by
  let ctx := fst S LL
  let possible := GuardedPrivateEnvelope.pins_poly.comp (ctx.fst'.snd'.prod (pins_poly.comp (snd S LL)))
  exact bool_and' possible (keeps_poly.comp ((ctx.fst'.fst'.fst'.prod ctx.snd').prod movePair_poly))

private theorem rowValue_poly : ComputableInPolyTime (fun x : Word × Clause Nat => x.2.eval x.1.contains)
    (encPair W R) B :=
  Clause.computableInPolyTime_eval (snd W R) (contains (fst (encPair W R) N).fst' (snd (encPair W R) N))

theorem lostRow_poly : ComputableInPolyTime (fun x : (CNF Nat × Word) × Word => lostRow x.1.1 x.1.2 x.2) K ORow := by
  let ctx := fst K R
  let row := snd K R
  let before := rowValue_poly.comp (ctx.fst'.snd'.prod row)
  let after := rowValue_poly.comp (ctx.snd'.prod row)
  have loses : ComputableInPolyTime (fun x : ((CNF Nat × Word) × Word) × Clause Nat =>
      x.2.eval x.1.1.2.contains && !(x.2.eval x.1.2.contains)) (encPair K R) B :=
    (bool_and' before ((bool_not.comp after).of_enc_eq (fun _ => rfl))).of_enc_eq (fun _ => rfl)
  exact findWithInput (test := fun (x : (CNF Nat × Word) × Word) r => r.eval x.1.2.contains && !r.eval x.2.contains)
    (fst (encPair C W) W).fst' loses

theorem eligible_poly : ComputableInPolyTime
    (fun x : (Oracle × Option (Clause Nat)) × Literal Nat => eligible x.1.1 x.1.2 x.2)
    (encPair (encPair O ORow) L) B := by
  let arg := encPair (encPair O ORow) L
  let ctx := fst arg R
  let edge := GuardImplicationTable.precedes_poly.comp
    ((fst (encPair arg R) L).fst'.fst'.fst'.prod
      ((fst (encPair arg R) L).fst'.snd'.prod (snd (encPair arg R) L)))
  let test := anyWithInput
    (test := fun (x : ((Oracle × Option (Clause Nat)) × Literal Nat) × Clause Nat) t =>
      GuardImplicationTable.precedes x.1.1.1 x.1.2 t)
    (snd arg R) edge
  exact (optionElimWithInput
    (body := fun (x : (Oracle × Option (Clause Nat)) × Literal Nat) r =>
      r.any (GuardImplicationTable.precedes x.1.1 x.2))
    (fst (encPair O ORow) L).snd' (const true) test).of_enc_eq
      (fun x => by cases x.1.2 <;> rfl)

theorem catalog_poly : ComputableInPolyTime catalog G R := by
  let name := snd G N
  let lower := name.prod (const (encOut := B) false)
  let upper := name.prod (const (encOut := B) true)
  exact flatMapWithInput (f := fun (_ : Plan) v => [(v,false),(v,true)]) (fst (encPair C W) O).snd'
    (cons' lower (cons' upper (const (encOut := R) [])))

attribute [local irreducible] eligible pairLegal lostRow move catalog in
theorem secondAt_poly : ComputableInPolyTime (fun x : (Plan × Word) × Literal Nat => secondAt x.1.1 x.1.2 x.2)
    M (encOption L) := by
  let ctx := (fst D L).fst'
  let seed := snd D L
  let good := eligible_poly.comp ((ctx.fst'.fst'.snd'.prod (fst D L).snd').prod seed)
  let legal := pairLegal_poly.comp (ctx.fst'.prod (ctx.snd'.prod seed))
  let scan := findWithInput
    (test := fun (x : ((Plan × Word) × Literal Nat) × Option (Clause Nat)) s =>
      eligible x.1.1.1.2 x.2 s && pairLegal x.1.1.1 x.1.1.2 (x.1.2,s))
    (catalog_poly.comp (fst M ORow).fst'.fst') (bool_and' good legal)
  let lost := lostRow_poly.comp
    ((((fst S L).fst'.fst'.fst').prod (fst S L).snd').prod move_poly)
  exact scan.comp (id'.prod lost)

attribute [local irreducible] secondAt in
theorem pick_poly : ComputableInPolyTime (fun x : (Plan × Word) × Clause Nat => pick x.1.1 x.1.2 x.2)
    Q (encOption LL) := by
  let input := fst Q L
  let first := snd Q L
  let found := secondAt_poly.comp (input.fst'.prod first)
  let paired := optionMapWithInput (f := fun (x : ((Plan × Word) × Clause Nat) × Literal Nat) s => (x.2,s))
    found ((fst (encPair Q L) L).snd'.prod (snd (encPair Q L) L))
  exact CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks.findSome_poly
    (snd S R) paired

attribute [local irreducible] pick legal move movePair in
theorem advance_poly : ComputableInPolyTime (fun x : Plan × Word => advance x.1 x.2) S W := by
  let rowTest := rowValue_poly.comp ((fst S R).snd'.prod (snd S R))
  let missed := findWithInput (test := fun (x : Plan × Word) (r : Clause Nat) => !(r.eval x.2.contains))
    (fst G W).fst'.fst' (bool_not.comp rowTest)
  let pairMove := movePair_poly.comp ((fst Q LL).fst'.prod (snd Q LL))
  let pairs := optionElimWithInput
    (body := fun (x : (Plan × Word) × Clause Nat) k => movePair x.1.1 x.1.2 k)
    pick_poly (fst S R).snd' pairMove
  let singleArg := (fst Q L).fst'.prod (snd Q L)
  let singles := findWithInput (test := fun (x : (Plan × Word) × Clause Nat) l => legal x.1.1 x.1.2 l)
    (snd S R) (legal_poly.comp singleArg)
  let useRow := optionElimWithInput (body := fun (x : (Plan × Word) × Clause Nat) l => move x.1.1 x.1.2 l)
    singles pairs (move_poly.comp singleArg)
  let result := optionElimWithInput (body := fun (x : Plan × Word) (r : Clause Nat) =>
      (r.find? (legal x.1 x.2)).elim ((pick x.1 x.2 r).elim x.2 (movePair x.1 x.2)) (move x.1 x.2))
    missed (snd G W) useRow
  exact result.of_enc_eq (fun x => by
    cases missedRow : x.1.1.1.find? (fun r => !r.eval x.2.contains) with
    | none => simp [advance,missedRow]
    | some r => cases single : r.find? (legal x.1 x.2) <;> simp [advance,missedRow,single])

attribute [local irreducible] plan Repair.repaired advance in
theorem finishRepairs_poly : ComputableInPolyTime (fun x : CNF Nat × CNF Nat => finishRepairs x.1 x.2) P W :=
  iterateWith (par := fun x : CNF Nat × CNF Nat => plan x.1 x.2) (step := advance)
    plan_poly ((length_list R).comp (fst C C)) repaired_poly advance_poly names_poly.polyBounded_length
    (fun x n _ => length_encList_sublist N (extraRounds_sublist x.1 x.2 n))

attribute [local irreducible] finishRepairs TwoSAT.solve in
theorem checkPair_poly : ComputableInPolyTime (fun x : CNF Nat × CNF Nat => checkPair x.1 x.2) P B := by
  let assignment := contains (finishRepairs_poly.comp (fst P N)) (snd P N)
  exact bool_and' (TwoSAT.computableInPolyTime_solve.comp (snd C C))
    (CNF.computableInPolyTime_eval (fst C C) assignment)

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch
