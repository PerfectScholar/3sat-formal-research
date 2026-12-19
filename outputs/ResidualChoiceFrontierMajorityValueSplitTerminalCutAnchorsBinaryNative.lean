import ResidualChoiceFrontierMajorityValueSplitTerminalCutAnchorsBinary
import ResidualChoiceFrontierMajorityValueSplitTerminalCutAnchorsGraphNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Anchors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedSharing (Triple Form encForm encTriple)
open Merge (Edges connected connected_poly)

set_option maxHeartbeats 1800000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev G := encList E
private abbrev Q := encPair encForm E
private abbrev V := encPair Q G
private abbrev T := encTriple
private abbrev Lit := BatchBinary.encLit
private abbrev ClauseEnc := BatchBinary.encRow
private abbrev O := encOption B
private abbrev ClauseView := State × Clause Nat
private abbrev X := encPair V ClauseEnc
private abbrev ItemView := ClauseView × Literal Nat
private abbrev I := encPair X Lit

theorem colour_poly : ComputableInPolyTime (fun p : State × Nat => colour p.1 p.2) (encPair V N) O := by
  let q := fst V N
  let pins := q.fst'.snd'
  let x := snd V N
  have lo := connected_poly.comp (q.snd'.prod (pins.fst'.prod x))
  have hi := connected_poly.comp (q.snd'.prod (pins.snd'.prod x))
  exact (lo.ite (const (some true)) (hi.ite (const (some false)) (const none))).of_enc_eq (fun _ => rfl)

theorem rowCNF_poly : ComputableInPolyTime rowCNF T encCNF := by
  let x := fst N E
  let y := (snd N E).fst'
  let z := (snd N E).snd'
  let u := const (encIn := T) (encOut := B) true
  let v := const (encIn := T) (encOut := B) false
  have empty := const (encIn := T) (encOut := ClauseEnc) ([] : Clause Nat)
  have first := cons' (x.prod v) (cons' (y.prod u) (cons' (z.prod u) empty))
  have second := cons' (x.prod u) (cons' (y.prod v) (cons' (z.prod v) empty))
  exact cons' first (cons' second (const ([] : CNF Nat)))

private theorem literalColour_poly : ComputableInPolyTime
    (fun p : ItemView => colour p.1.1 p.2.1) I O := by
  let d := (fst X Lit).fst'
  let l := snd X Lit
  exact (colour_poly.comp (d.prod l.fst')).of_enc_eq (fun _ => rfl)

private theorem satisfied_poly : ComputableInPolyTime
    (fun p : ClauseView => p.2.any (fun l => colour p.1 l.1 == some l.2)) X B := by
  have already := beq literalColour_poly ((optionSome B).comp (snd X Lit).snd')
  exact anyWithInput (test := fun (p : ClauseView) (l : Literal Nat) => colour p.1 l.1 == some l.2)
    (snd V ClauseEnc) already

private theorem unmarked_poly : ComputableInPolyTime
    (fun p : ClauseView => p.2.filter (fun l => (colour p.1 l.1).isNone)) X ClauseEnc := by
  have test : ComputableInPolyTime (fun p : ItemView => (colour p.1.1 p.2.1).isNone) I B :=
    (bool_not.comp (optionIsSome literalColour_poly)).of_enc_eq
      (fun p => by cases h : colour p.1.1 p.2.1 <;> simp [h])
  exact filterWithInput (test := fun (p : ClauseView) (l : Literal Nat) => (colour p.1 l.1).isNone)
    (snd V ClauseEnc) test

theorem clauseResidual_poly : ComputableInPolyTime
    (fun p : ClauseView => clauseResidual p.1 p.2) X encCNF := by
  have left := cons' unmarked_poly (const (encOut := encCNF) ([] : CNF Nat))
  exact (satisfied_poly.ite (const ([] : CNF Nat)) left).of_enc_eq (fun _ => rfl)

theorem implied_poly : ComputableInPolyTime (fun p : State × Triple => implied p.1 p.2) (encPair V T) B := by
  let g := (fst V T).snd'
  let row := snd V T
  have x := row.fst'
  have y := row.snd'.fst'
  have z := row.snd'.snd'
  have l := connected_poly.comp (g.prod (x.prod y))
  have r := connected_poly.comp (g.prod (x.prod z))
  exact (bool_or' l r).of_enc_eq (fun _ => rfl)

theorem rowResidual_poly : ComputableInPolyTime (fun p : State × Triple => rowResidual p.1 p.2)
    (encPair V T) encCNF := by
  let X := encPair V T
  have step := clauseResidual_poly.comp ((fst X ClauseEnc).fst'.prod (snd X ClauseEnc))
  have body := flatMapWithInput (f := fun (p : State × Triple) c => clauseResidual p.1 c)
    (rowCNF_poly.comp (snd V T)) step
  exact (implied_poly.ite (const ([] : CNF Nat)) body).of_enc_eq (fun _ => rfl)

theorem compile_poly : ComputableInPolyTime compile V encCNF := by
  let names := (fst Q G).snd'
  have l := cons' names.fst' (const ([] : List Nat))
  have r := cons' names.snd' (const ([] : List Nat))
  have pinned := Merge.pinned_poly.comp ((snd Q G).prod (l.prod r))
  have slice := rowResidual_poly.comp ((fst V T).prod (snd V T))
  have raw := flatMapWithInput (f := fun (v : State) t => rowResidual v t) (fst Q G).fst' slice
  exact (listAppend' pinned raw).of_enc_eq (fun _ => rfl)

theorem narrow_poly : ComputableInPolyTime narrow encCNF B := by
  let c := snd encCNF ClauseEnc
  have measure := (length_list Lit).comp c
  exact allWithInput (test := fun (_ : CNF Nat) r => r.length ≤ 2) id'
    (unary_le' measure (const 2))

private theorem answer_poly : ComputableInPolyTime (fun p : State =>
    if connected p.2 p.1.2.1 p.1.2.2 then some false
    else if narrow (compile p) then some (TwoSAT.solve (compile p)) else none) V O := by
  have closed := connected_poly.comp ((snd Q G).prod (fst Q G).snd')
  have ready := narrow_poly.comp compile_poly
  have solve := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp compile_poly)
  exact (closed.ite (const (some false)) (ready.ite solve (const none))).of_enc_eq (fun _ => rfl)

theorem decide_poly : ComputableInPolyTime decide Q O :=
  (answer_poly.comp (id'.prod saturated_poly)).of_enc_eq (fun _ => rfl)

theorem solve_poly : ComputableInPolyTime solve Q O := by
  have run := optionElimWithInput (body := fun (_ : Query) b => some b)
    decide_poly Ports.Bundle.solve_poly ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun q => by cases h : decide q <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Anchors
