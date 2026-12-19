import ResidualImplicationWitnessRepair
import ResidualPrivateLinkCoreWitness

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardImplicationTable (Oracle encOracle)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 5200
set_option maxHeartbeats 980000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encOption B
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev W := encList N
private abbrev O := encOracle
private abbrev P := encPair C C
private abbrev G := encPair (encPair C W) O
private abbrev S := encPair G W
private abbrev M := encPair S L
private abbrev U := encPair (encPair (encPair O L) W) N
private abbrev K := encPair (encPair C W) W
private abbrev F := encPair S R

theorem revise_poly : ComputableInPolyTime
    (fun x : ((Oracle × Literal Nat) × Word) × Nat => revise x.1.1.1 x.1.1.2 x.1.2.contains x.2)
    U B := by
  let left := fst (encPair (encPair O L) W) N
  let name := snd (encPair (encPair O L) W) N
  let flag (b : Bool) := GuardImplicationTable.precedes_poly.comp
    (left.fst'.fst'.prod (left.fst'.snd'.prod (name.prod (const b))))
  exact ite' (flag true) (const true) (ite' (flag false) (const false) (contains left.snd' name))

theorem names_poly : ComputableInPolyTime (fun x : CNF Nat × CNF Nat => names x.1 x.2) P W :=
  (CNF.computableInPolyTime_distinctVars N).comp (listAppend' (fst C C) (snd C C))

theorem plan_poly : ComputableInPolyTime (fun x : CNF Nat × CNF Nat => plan x.1 x.2) P G :=
  ((fst C C).prod names_poly).prod (GuardImplicationTable.build_poly.comp (snd C C))

theorem initial_poly : ComputableInPolyTime (fun x : CNF Nat × CNF Nat => initial x.1 x.2) P W :=
  filterWithInput (test := fun (x : CNF Nat × CNF Nat) v => completion x.1 x.2 v) names_poly completion_poly

attribute [local irreducible] revise in
theorem move_poly : ComputableInPolyTime (fun x : (Plan × Word) × Literal Nat => move x.1.1 x.1.2 x.2) M W := by
  let env := fst M N
  let origin := env.fst'.fst'.snd'.prod env.snd'
  let args := (origin.prod env.fst'.snd').prod (snd M N)
  exact filterWithInput (test := fun (x : (Plan × Word) × Literal Nat) v => revise x.1.1.2 x.2 x.1.2.contains v)
    (fst S L).fst'.fst'.snd' (revise_poly.comp args)

private theorem rowValue_poly : ComputableInPolyTime (fun p : Word × Clause Nat => p.2.eval p.1.contains)
    (encPair W R) B :=
  Clause.computableInPolyTime_eval (snd W R) (contains (fst (encPair W R) N).fst' (snd (encPair W R) N))

theorem keeps_poly : ComputableInPolyTime (fun x : (CNF Nat × Word) × Word => keeps x.1.1 x.1.2 x.2) K B := by
  let env := fst K R
  let r := snd K R
  let before := rowValue_poly.comp (env.fst'.snd'.prod r)
  let after := rowValue_poly.comp (env.snd'.prod r)
  have preserves : ComputableInPolyTime (fun x : ((CNF Nat × Word) × Word) × Clause Nat =>
      !(x.2.eval x.1.1.2.contains) || x.2.eval x.1.2.contains) (encPair K R) B :=
    (bool_or' (bool_not.comp before) after).of_enc_eq (fun _ => rfl)
  exact allWithInput (test := fun (x : (CNF Nat × Word) × Word) (r : Clause Nat) =>
    !(r.eval x.1.2.contains) || r.eval x.2.contains)
    (fst (encPair C W) W).fst' preserves

attribute [local irreducible] keeps move ProjectedPins.Shared.check in
theorem legal_poly : ComputableInPolyTime (fun x : (Plan × Word) × Literal Nat => legal x.1.1 x.1.2 x.2) M B := by
  let env := fst S L
  let source := env.fst'.fst'.fst'
  let one := cons' (snd S L) (const (encOut := R) [])
  let possible := GuardedPrivateEnvelope.pins_poly.comp (env.fst'.snd'.prod one)
  exact bool_and' possible (keeps_poly.comp ((source.prod env.snd').prod move_poly))

attribute [local irreducible] legal move in
theorem step_poly : ComputableInPolyTime (fun x : Plan × Word => step x.1 x.2) S W := by
  let rows := (fst G W).fst'.fst'
  let rowTest := rowValue_poly.comp ((fst S R).snd'.prod (snd S R))
  have fails : ComputableInPolyTime (fun x : (Plan × Word) × Clause Nat =>
      !(x.2.eval x.1.2.contains)) F B := (bool_not.comp rowTest).of_enc_eq (fun _ => rfl)
  let missed := findWithInput (test := fun (x : Plan × Word) (r : Clause Nat) => !(r.eval x.2.contains))
    rows fails
  let seed := findWithInput (test := fun (x : (Plan × Word) × Clause Nat) l => legal x.1.1 x.1.2 l)
    (snd S R) (legal_poly.comp ((fst F L).fst'.prod (snd F L)))
  let update := move_poly.comp ((fst F L).fst'.prod (snd F L))
  let choose := optionElimWithInput (body := fun (x : (Plan × Word) × Clause Nat) l => move x.1.1 x.1.2 l)
    seed (fst S R).snd' update
  let result := optionElimWithInput (body := fun (x : Plan × Word) (r : Clause Nat) =>
    (r.find? (legal x.1 x.2)).elim x.2 (move x.1 x.2)) missed (snd G W) choose
  exact result.of_enc_eq (fun x => by
    cases h : x.1.1.1.find? (fun r => !r.eval x.2.contains) with
    | none => simp [step,h]
    | some r => cases k : r.find? (legal x.1 x.2) <;> simp [step,h,k])

attribute [local irreducible] plan initial step in
theorem repaired_poly : ComputableInPolyTime (fun x : CNF Nat × CNF Nat => repaired x.1 x.2) P W :=
  iterateWith (par := fun x : CNF Nat × CNF Nat => plan x.1 x.2) (step := step)
    plan_poly ((length_list R).comp (fst C C)) initial_poly step_poly names_poly.polyBounded_length
    (fun x n _ => length_encList_sublist N (rounds_sublist x.1 x.2 n))

attribute [local irreducible] repaired TwoSAT.solve in
theorem check_poly : ComputableInPolyTime (fun x : CNF Nat × CNF Nat => check x.1 x.2) P B := by
  let assignment := contains (repaired_poly.comp (fst P N)) (snd P N)
  exact bool_and' (TwoSAT.computableInPolyTime_solve.comp (snd C C))
    (CNF.computableInPolyTime_eval (fst C C) assignment)

attribute [local irreducible] check Witness.clean prepared in
theorem probe_poly : ComputableInPolyTime (fun x : (CNF Nat × CNF Nat) × Clause Nat => probe x.1.1 x.1.2 x.2)
    (encPair P R) B :=
  check_poly.comp ((fst P R).fst'.prod (Witness.clean_poly.comp prepared_poly))

attribute [local irreducible] probe pool TwoSAT.solve in
theorem finish_poly : ComputableInPolyTime (fun x : CNF Nat × CNF Nat => finish x.1 x.2) P V := by
  let tried := anyWithInput (test := fun (x : CNF Nat × CNF Nat) r => probe x.1 x.2 r)
    (pool_poly.comp (fst C C)) probe_poly
  let blocked := bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (snd C C))
  exact ite' blocked (const (some false)) (ite' tried (const (some true)) (const none))

attribute [local irreducible] probe close finish in
theorem run_poly : ComputableInPolyTime run C V := by
  let ready := probe_poly.comp ((id'.prod (const ([] : CNF Nat))).prod (const ([] : Clause Nat)))
  exact ite' ready (const (some true)) (finish_poly.comp (id'.prod close_poly))

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair
