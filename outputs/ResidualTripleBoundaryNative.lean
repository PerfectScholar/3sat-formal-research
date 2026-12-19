import ResidualTripleBoundaryRead
import ResidualComplementaryTripleNative

/-! The sixty-four local masks and every raw-input recognition scan have a native polynomial cost. -/
namespace CanonicalResidual.ComplementaryTriple.Boundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encPiece := encPair encRow encRow
private abbrev encPieces := encList encPiece
private abbrev encPhase := encPair encBool (encPair encBool encBool)
private abbrev encMask := encList encUnary
private abbrev encSite := encPair encPiece encUnary

set_option maxRecDepth 8192

section
attribute [local irreducible] masks

private theorem slots_poly : ComputableInPolyTime slots encPieces encRow := by
  exact flatMapWithInput (f := fun (_ : List Piece) (p : Piece) => p.1) id' (snd encPieces encPiece).fst'

private theorem outside_poly : ComputableInPolyTime outside encPieces encRow := by
  exact flatMapWithInput (f := fun (_ : List Piece) (p : Piece) => p.2) id' (snd encPieces encPiece).snd'

private theorem select_poly : ComputableInPolyTime (fun p : List Piece × List Nat => select p.1 p.2)
    (encPair encPieces encMask) encPieces := by
  let query := encPair encPieces encMask
  let keys := (fst query encSite).snd'
  let idx := (snd query encSite).snd'
  have indexed := (zipIdx encPiece).comp (fst encPieces encMask)
  have selected := filterWithInput (test := fun (p : List Piece × List Nat) (site : Piece × Nat) => p.2.contains site.2)
    indexed (contains keys idx)
  exact (ComputableInPolyTime.map (fst encPiece encUnary)).comp selected

private theorem candidates_poly : ComputableInPolyTime candidates encPieces (encList encPieces) := by
  have choices := mapWithInput (f := select)
    (const (encIn := encPieces) (encOut := encList encMask) masks) select_poly
  have run := (AutarkyProfile.dedup_poly encPieces).comp choices
  apply run.of_enc_eq
  intro xs
  unfold candidates
  rfl

private theorem holds_poly : ComputableInPolyTime (fun p : Phase × Piece => holds p.1 p.2) (encPair encPhase encPiece) encBool := by
  let query := encPair encPhase encPiece
  let state := (fst query encLit).fst'
  let lit := snd query encLit
  have test := beq (computableInPolyTime_atPhase.comp (state.prod lit.fst')) lit.snd'
  have normalized : ComputableInPolyTime (fun p : (Phase × Piece) × Literal Nat => atPhase p.1.1 p.2.1 == p.2.2)
      (encPair query encLit) encBool := test.of_enc_eq (fun _ => rfl)
  exact anyWithInput (test := fun (p : Phase × Piece) (l : Literal Nat) => atPhase p.1 l.1 == l.2)
    (snd encPhase encPiece).fst' normalized

private theorem feasible_poly : ComputableInPolyTime feasible encPieces encBool := by
  let query := encPair encPieces encPhase
  let state := (fst query encPiece).snd'
  let piece := snd query encPiece
  have run := holds_poly.comp (state.prod piece)
  have test : ComputableInPolyTime (fun p : (List Piece × Phase) × Piece => holds p.1.2 p.2)
      (encPair query encPiece) encBool := run.of_enc_eq (fun _ => rfl)
  have every := allWithInput (test := fun (p : List Piece × Phase) r => holds p.2 r) (fst encPieces encPhase) test
  exact anyWithInput (test := fun (xs : List Piece) (s : Phase) => xs.all (holds s))
    (const (encOut := encList encPhase) phases) every

private theorem accepted_poly : ComputableInPolyTime accepted encPieces encBool :=
  bool_and' (unary_le' ((length_list encLit).comp outside_poly) (const 6)) (bool_not.comp feasible_poly)

theorem project_poly : ComputableInPolyTime project encPieces encCNF := by
  have run := (ComputableInPolyTime.map outside_poly).comp ((filter accepted_poly).comp candidates_poly)
  apply run.of_enc_eq
  intro xs
  unfold project
  rfl

private theorem piece_poly : ComputableInPolyTime (fun p : Anchor × Clause Nat => clausePart p.1 p.2) encAtRow encPiece := by
  let anchor := (fst encAtRow encLit).fst'
  let lit := snd encAtRow encLit
  have normalized := computableInPolyTime_normalize.comp (anchor.prod lit)
  have test : ComputableInPolyTime (fun p : (Anchor × Clause Nat) × Literal Nat => normalize p.1.1 p.2)
      (encPair encAtRow encLit) encLit := normalized.of_enc_eq (fun _ => rfl)
  have inside := mapWithInput (f := fun (p : Anchor × Clause Nat) l => normalize p.1 l) computableInPolyTime_innerLits test
  exact inside.prod computableInPolyTime_outerLits

private theorem onRow_poly (test : Anchor → Clause Nat → Bool)
    (poly : ComputableInPolyTime (fun p : Anchor × Clause Nat => test p.1 p.2) encAtRow encBool) :
    ComputableInPolyTime (fun p : (Anchor × CNF Nat) × Clause Nat => test p.1.1 p.2) (encPair encInput encRow) encBool := by
  have run := poly.comp ((fst encInput encRow).fst'.prod (snd encInput encRow))
  exact run.of_enc_eq (fun _ => rfl)

private theorem read_poly : ComputableInPolyTime (fun p : Anchor × CNF Nat => read p.1 p.2) encInput encPieces := by
  have member := bool_or' computableInPolyTime_isAnchor computableInPolyTime_isOpposite
  have marked := bool_and' touches_poly (bool_not.comp member)
  have test := onRow_poly (fun k r => touches k r && skipPair k r) marked
  have chosen := filterWithInput (test := fun (p : Anchor × CNF Nat) r => touches p.1 r && skipPair p.1 r)
    (snd encAnchor encCNF) test
  have run := piece_poly.comp ((fst encInput encRow).fst'.prod (snd encInput encRow))
  have readOne : ComputableInPolyTime (fun p : (Anchor × CNF Nat) × Clause Nat => clausePart p.1.1 p.2)
      (encPair encInput encRow) encPiece := run.of_enc_eq (fun _ => rfl)
  exact mapWithInput (f := fun (p : Anchor × CNF Nat) r => clausePart p.1 r) chosen readOne

private theorem goodTest_poly : ComputableInPolyTime goodTest encPieces encBool := by
  have original := (length_list encLit).comp slots_poly
  have deduped := (length_list encLit).comp ((AutarkyProfile.dedup_poly encLit).comp slots_poly)
  have unique := decide_eq' deduped original
  let l := snd encPieces encLit
  have valid := allWithInput (test := fun (_ : List Piece) (l : Literal Nat) => decide (l.1 < 3))
    slots_poly (binary_lt' l.fst' (const 3))
  let p := snd encPieces encPiece
  have a := (length_list encLit).comp p.fst'
  have b := (length_list encLit).comp p.snd'
  have row := bool_and' (unary_lt' (const 0) a) (unary_le' (unary_add' a b) (const 3))
  have widths := allWithInput (test := fun (_ : List Piece) (p : Piece) =>
    decide (0 < p.1.length) && decide (p.1.length + p.2.length ≤ 3)) id' row
  have out := bool_and' (bool_and' unique valid) widths
  exact out.of_enc_eq (fun _ => rfl)

private theorem check_poly : ComputableInPolyTime (fun p : Anchor × CNF Nat => check p.1 p.2) encInput encBool := by
  have pos := anyWithInput (test := fun (p : Anchor × CNF Nat) r => isAnchor p.1 r)
    (snd encAnchor encCNF) (onRow_poly isAnchor computableInPolyTime_isAnchor)
  have neg := anyWithInput (test := fun (p : Anchor × CNF Nat) r => isOpposite p.1 r)
    (snd encAnchor encCNF) (onRow_poly isOpposite computableInPolyTime_isOpposite)
  exact bool_and' (bool_and' (bool_and' (distinct_poly.comp (fst encAnchor encCNF)) pos) neg) (goodTest_poly.comp read_poly)

theorem compile_poly : ComputableInPolyTime (fun p : Anchor × CNF Nat => compile p.1 p.2) encInput encCNF := by
  have run := listAppend' computableInPolyTime_remainder (project_poly.comp read_poly)
  apply run.of_enc_eq
  intro p
  unfold compile
  rfl

private theorem find_poly : ComputableInPolyTime find encCNF (encOption encRow) := by
  have width := decide_eq' (length_list encLit) (const (encOut := encUnary) 3)
  have query := (anchorOf_poly.comp (snd encCNF encRow)).prod (fst encCNF encRow)
  have pass := check_poly.comp query
  have test : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => check (anchorOf p.2) p.1)
      (encPair encCNF encRow) encBool := pass.of_enc_eq (fun _ => rfl)
  have run := findWithInput (test := fun f r => check (anchorOf r) f) (filter width) test
  exact run.of_enc_eq (fun _ => rfl)

theorem tryProject_poly : ComputableInPolyTime tryProject encCNF (encOption encCNF) := by
  have query := (anchorOf_poly.comp (snd encCNF encRow)).prod (fst encCNF encRow)
  apply (optionElimWithInput (body := fun (f : CNF Nat) r => some (compile (anchorOf r) f)) find_poly
    (const none) ((optionSome encCNF).comp (compile_poly.comp query))).of_enc_eq
  intro f
  cases h : find f <;> simp [tryProject,h]

end

set_option maxHeartbeats 1500000 in
theorem intact_still_ternary : tryProject intact = some [[(3,true),(4,false),(5,true)]] := by decide

end CanonicalResidual.ComplementaryTriple.Boundary

#print axioms CanonicalResidual.ComplementaryTriple.Boundary.project_poly
#print axioms CanonicalResidual.ComplementaryTriple.Boundary.tryProject_poly
#print axioms CanonicalResidual.ComplementaryTriple.Boundary.intact_still_ternary
