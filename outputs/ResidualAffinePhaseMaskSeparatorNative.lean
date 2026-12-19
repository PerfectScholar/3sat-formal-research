import ResidualAffinePhaseMaskSeparatorSolver
import ResidualAffinePhaseMaskJointFactorsNative
import ResidualAffineRelativeBasisNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Separator

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open TwoTerminal (Names)

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev Q := encQuery
private abbrev V := encPair G K
private abbrev H := encPair Q K
private abbrev P := encPair (encPair Q Q) V
private abbrev O := encOption B
private abbrev W := encList B
private abbrev EB := encPair E B

theorem leftBoard_poly : ComputableInPolyTime (fun p : Equations × Names => leftBoard p.1 p.2) V G :=
  AffineRows.project_poly.comp ((fst G K).prod Factors.outsideNames_poly)

theorem rightBoard_poly : ComputableInPolyTime (fun p : Equations × Names => rightBoard p.1 p.2) V G :=
  AffineRows.project_poly

attribute [local irreducible] leftBoard rightBoard in
theorem bridge_poly : ComputableInPolyTime (fun p : Equations × Names => bridge p.1 p.2) V G := by
  have base : ComputableInPolyTime (fun p : Equations × Names => leftBoard p.1 p.2 ++ rightBoard p.1 p.2) V G :=
    listAppend' (encIn := V) (encA := E) leftBoard_poly rightBoard_poly
  have input := base.prod (fst G K)
  have result := AffineRelativeBasis.select_poly.comp input
  exact result.of_enc_eq (fun _ => rfl)

attribute [local irreducible] leftBoard rightBoard bridge in
theorem prepare_poly : ComputableInPolyTime (fun p : Query × Names => prepare p.1 p.2) H P := by
  let cut := snd Q K
  let q := fst Q K
  let board := q.fst'.prod cut
  let clauses := q.snd'.prod cut
  let left := (leftBoard_poly.comp board).prod (TwoTerminal.localRows_poly.comp clauses)
  let right := (rightBoard_poly.comp board).prod (TwoTerminal.outsideRows_poly.comp clauses)
  exact (left.prod right).prod ((bridge_poly.comp board).prod cut)

private theorem vars_poly : ComputableInPolyTime (fun e : Eqn => e.vars) E K := by fun_prop

private theorem rhs_poly : ComputableInPolyTime (fun e : Eqn => e.rhs) E B := by fun_prop

private theorem varsSide_poly (left : Bool) :
    ComputableInPolyTime (fun p : Names × Eqn => if left then leftVars p.1 p.2 else rightVars p.1 p.2)
      (encPair K E) K := by
  let i := encPair K E
  let names := fst i N
  let v := snd i N
  have present := contains names.fst' v
  cases left
  · have absent := bool_not.comp present
    exact filterWithInput (encIn := i) (encA := N)
      (test := fun (p : Names × Eqn) (v : Nat) => !(p.1.contains v)) (vars_poly.comp (snd K E)) absent
  · exact filterWithInput (test := fun p v => p.1.contains v) (vars_poly.comp (snd K E)) present

theorem pins_poly (left : Bool) : ComputableInPolyTime
    (fun p : (Equations × Names) × List Bool =>
      if left then leftPins p.1.2 p.1.1 p.2 else rightPins p.1.2 p.1.1 p.2) (encPair V W) G := by
  let i := encPair V W
  let source := fst V W
  let zip := (ComputableInPolyTime.zip E B).comp (source.fst'.prod (snd V W))
  let args := fst i EB
  let pair := snd i EB
  have vars := (varsSide_poly left).comp (args.fst'.snd'.prod pair.fst')
  cases left
  · exact mapWithInput zip
      (encAffineEquation_mk_polyTime N vars (bool_xor.comp ((rhs_poly.comp pair.fst').prod pair.snd')))
  · exact mapWithInput zip (encAffineEquation_mk_polyTime N vars pair.snd')

private theorem withPins_poly :
    ComputableInPolyTime (fun p : Query × Equations => withPins p.1 p.2) (encPair Q G) Q :=
  (listAppend' (fst Q G).fst' (snd Q G)).prod (fst Q G).snd'

attribute [local irreducible] leftPins rightPins withPins Joint.solve in
theorem branch_poly : ComputableInPolyTime (fun p : Plan × List Bool => branch p.1 p.2) (encPair P W) O := by
  let p := fst P W
  have input := p.snd'.prod (snd P W)
  have left := Joint.solve_poly.comp (withPins_poly.comp (p.fst'.fst'.prod ((pins_poly true).comp input)))
  have right := Joint.solve_poly.comp (withPins_poly.comp (p.fst'.snd'.prod ((pins_poly false).comp input)))
  have no := bool_or' (beq left (const (some false))) (beq right (const (some false)))
  have yes := bool_and' (beq left (const (some true))) (beq right (const (some true)))
  exact no.ite (const (some false)) (yes.ite (const (some true)) (const none))

theorem somePhase_poly : ComputableInPolyTime somePhase (encList O) O := by
  let i := encList O
  let o := snd i O
  have yes := anyWithInput (test := fun (_ : List (Option Bool)) r => r == some true)
    id' (beq o (const (some true)))
  have no := allWithInput (test := fun (_ : List (Option Bool)) r => r == some false)
    id' (beq o (const (some false)))
  exact yes.ite (const (some true)) (no.ite (const (some false)) (const none))

attribute [local irreducible] branch somePhase ClosedComponentSqueeze.assignments in
theorem inspect_poly (cap : Nat) : ComputableInPolyTime (inspect cap) P O := by
  let rows := (snd (encPair Q Q) V).fst'
  have names := (map (const (encIn := E) (encOut := N) 0)).comp rows
  have fit := unary_le' ((length_list N).comp names) (const cap)
  have words := (ClosedComponentSqueeze.assignments_poly cap).comp names
  have tests := mapWithInput (f := branch) words branch_poly
  exact (fit.ite (somePhase_poly.comp tests) (const none)).of_enc_eq (fun p => by
    unfold inspect
    simp only [Function.comp_apply,wordNames,decide_eq_true_eq]
    rfl)

private theorem first_poly : ComputableInPolyTime (fun xs : List (Option Bool) => xs.findSome? id)
    (encList O) O := by
  let i := encList O
  have found := findWithInput (test := fun (_ : List (Option Bool)) r => r.isSome)
    (id' (encIn := i)) (optionIsSome (snd i O))
  have result := optionElimWithInput (body := fun (_ : List (Option Bool)) r => r)
    found (const none) (snd i O)
  exact result.of_enc_eq (fun xs => congrArg O (by
    induction xs with
    | nil => rfl
    | cons head tail ih =>
      cases head with
      | none => simpa using ih
      | some bit => simp))

attribute [local irreducible] observed inspect prepare in
theorem direct_poly (cap : Nat) : ComputableInPolyTime (direct cap) Q O := by
  have cs := ClosedComponentSqueeze.components_poly.comp (snd G C)
  have tests := mapWithInput (f := fun q cut => inspect cap (prepare q cut)) cs
    ((inspect_poly cap).comp prepare_poly)
  exact first_poly.comp (tests.comp observed_poly)

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q O := by
  have returnBit := (optionSome B).comp (snd Q B)
  exact (optionElimWithInput (body := fun (_ : Query) bit => some bit) (direct_poly cap)
    Joint.solve_poly returnBit).of_enc_eq (fun q => by unfold solve; cases direct cap q <;> rfl)

theorem tryMask_poly : ComputableInPolyTime tryMask encProbe O := (solve_poly 2).comp compileMixed_poly

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q (encPair N B)
  let q := fst Q (encPair N B)
  have found := beq tryMask_poly (const (some true))
  have unit := AffineClauseLearning.pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact found.ite ((cons' unit q.fst').prod q.snd') q

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Separator
