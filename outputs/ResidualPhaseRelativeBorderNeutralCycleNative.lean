import ResidualPhaseRelativeBorderNeutralCycleRun
import ResidualUniqueAutarky

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralCycle

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev V := encNat
private abbrev N := encList V
private abbrev G := encPair V (encPair V V)
private abbrev S := encList G
private abbrev I := encPair C S

set_option maxHeartbeats 1150000

private theorem left_poly : ComputableInPolyTime left G V := fst V (encPair V V)
private theorem right_poly : ComputableInPolyTime right G V := (snd V (encPair V V)).fst'
private theorem port_poly : ComputableInPolyTime port G V := (snd V (encPair V V)).snd'

private theorem inside_poly : ComputableInPolyTime inside S N := map left_poly

private theorem ports_poly : ComputableInPolyTime ports S N := map port_poly

private theorem gateRows_poly : ComputableInPolyTime gateRows G C := by
  have signs (b : Bool) : ComputableInPolyTime (fun g => signed g b) G R :=
    cons' (left_poly.prod (const b))
      (cons' (right_poly.prod (const b)) (cons' (port_poly.prod (const b)) (const [])))
  exact cons' (signs true) (cons' (signs false) (const []))

theorem rows_poly : ComputableInPolyTime rows S C :=
  flatMapWithInput (f := fun (_ : List Gate) gate => gateRows gate) id' (gateRows_poly.comp (snd S G))

theorem shapeCheck_poly : ComputableInPolyTime shapeCheck S encBool := by
  have nonempty := bool_not.comp (listIsEmpty' G)
  have unique := beq ((length_list V).comp ((AutarkyProfile.dedup_poly V).comp inside_poly))
    ((length_list V).comp inside_poly)
  have next := listAppend' (listDropWithInput inside_poly (const 1)) (listTakeWithInput inside_poly (const 1))
  have links := beq (map right_poly) next
  have checked := allWithInput
    (test := fun (ring : List Gate) named => !(inside ring).contains named) ports_poly
    (bool_not.comp (contains (inside_poly.comp (fst S V)) (snd S V)))
  exact bool_and' (bool_and' (bool_and' nonempty unique) links) checked

private theorem contained_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => contained p.1 p.2)
    (encPair R R) encBool :=
  allWithInput (fst R R) (contains (fst (encPair R R) L).snd' (snd (encPair R R) L))

private theorem covered_poly : ComputableInPolyTime (fun p : CNF Nat × List Gate => covered p.1 p.2) I encBool := by
  let env := encPair C C
  let query := encPair env R
  have options := anyWithInput (test := fun (p : (CNF Nat × CNF Nat) × Clause Nat) r => contained r p.2)
    (fst env R).snd' (contained_poly.comp ((snd query R).prod (fst query R).snd'))
  have tests := allWithInput (test := fun (p : CNF Nat × CNF Nat) r => p.2.any (fun q => contained q r))
    (fst C C) options
  have localRows := TwoTerminal.localRows_poly.comp ((fst C S).prod (inside_poly.comp (snd C S)))
  exact tests.comp (localRows.prod (rows_poly.comp (snd C S)))

private theorem live_poly : ComputableInPolyTime (fun p : CNF Nat × List Gate => live p.1 p.2) I encBool :=
  anyWithInput (test := fun (p : CNF Nat × List Gate) name => p.1.distinctVars.contains name)
    (inside_poly.comp (snd C S))
    (contains ((CNF.computableInPolyTime_distinctVars encNat).comp (fst I V).fst') (snd I V))

theorem accepts_poly : ComputableInPolyTime (fun p : CNF Nat × List Gate => accepts p.1 p.2) I encBool :=
  bool_and' (bool_and' (shapeCheck_poly.comp (snd C S)) live_poly) covered_poly

theorem tryErase_poly : ComputableInPolyTime (fun p : CNF Nat × List Gate => tryErase p.1 p.2) I (encOption C) := by
  have outside := TwoTerminal.outsideRows_poly.comp ((fst C S).prod (inside_poly.comp (snd C S)))
  exact accepts_poly.ite ((optionSome C).comp outside) (const none)

theorem ordered_poly : ComputableInPolyTime ordered C S := by
  have signs := allWithInput (test := fun (_ : Clause Nat) (l : Literal Nat) => l.2) id' (snd R L).snd'
  have positive : ComputableInPolyTime positiveTriple R encBool :=
    bool_and' (beq (length_list L) (const 3)) signs
  have pos (i : Nat) := (fst V encBool).comp (EUThreeSAT.computableInPolyTime_literalAt i)
  have gate : ComputableInPolyTime readGate R G := (pos 0).prod ((pos 1).prod (pos 2))
  exact (map gate).comp (filter positive)

theorem prepare_poly : ComputableInPolyTime prepare C C := by
  have hit := tryErase_poly.comp (id'.prod ordered_poly)
  apply (optionElimWithInput (body := fun (_ : CNF Nat) g => g) hit id' (snd C C)).of_enc_eq
  intro f
  change C ((tryErase f (ordered f)).getD f)=C ((tryErase f (ordered f)).elim f id)
  cases tryErase f (ordered f) <;> rfl

theorem solve_poly : ComputableInPolyTime solve C (encOption encBool) :=
  NeutralPivot.solve_poly.comp prepare_poly

end CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralCycle
