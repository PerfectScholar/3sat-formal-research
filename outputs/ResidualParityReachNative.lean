import ResidualParityOrientation
import ResidualUniformAutarkyNative

/-! All rounds are charged in the binary name encoding, including empty and conflicting inputs. -/
namespace CanonicalResidual.ParityReach

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encMark := BatchBinary.encLit
abbrev encMarks := encList encMark
abbrev encEdge := encPair encNat encMark
abbrev encEdges := encList encEdge
abbrev encProblem := encPair encEdges encMarks

private abbrev encGrow := encPair encProblem encMarks
private abbrev encQuery := encPair encEdges (encPair encMark encMark)
private abbrev encTarget := encPair encGrow encMark

private theorem copies_poly : ComputableInPolyTime copies encNat encMarks :=
  cons' (id'.prod (const false)) (cons' (id'.prod (const true)) (const []))

private theorem edgesStates_poly :
    ComputableInPolyTime (fun es : List Edge => es.flatMap (fun e => copies e.1 ++ copies e.2.1))
      encEdges encMarks := by
  have copiesEdge : ComputableInPolyTime (fun p : List Edge × Edge => copies p.2.1 ++ copies p.2.2.1)
      (encPair encEdges encEdge) encMarks := by
    let edge := snd encEdges encEdge
    exact listAppend' (copies_poly.comp edge.fst') (copies_poly.comp edge.snd'.fst')
  exact flatMapWithInput id' copiesEdge

theorem states_poly : ComputableInPolyTime states encProblem encMarks := by
  have anchorCopies : ComputableInPolyTime
      (fun as : List Mark => as.flatMap (fun a => copies a.1)) encMarks encMarks :=
    flatMapWithInput id' (copies_poly.comp (snd encMarks encMark).fst')
  exact listAppend' (edgesStates_poly.comp (fst encEdges encMarks))
    (anchorCopies.comp (snd encEdges encMarks))

set_option maxHeartbeats 650000 in
private theorem adjacent_poly :
    ComputableInPolyTime (fun p : List Edge × (Mark × Mark) => adjacent p.1 p.2.1 p.2.2)
      encQuery encBool := by
  let edge := snd encQuery encEdge
  let marks := (fst encQuery encEdge).snd'
  let a := marks.fst'
  let b := marks.snd'
  have phase := beq edge.snd'.snd' (bool_xor.comp (a.snd'.prod b.snd'))
  have forward := bool_and' (beq edge.fst' a.fst') (beq edge.snd'.fst' b.fst')
  have back := bool_and' (beq edge.fst' b.fst') (beq edge.snd'.fst' a.fst')
  exact anyWithInput (fst encEdges (encPair encMark encMark)) (bool_and' phase (bool_or' forward back))

set_option maxHeartbeats 650000 in
theorem grow_poly :
    ComputableInPolyTime (fun p : Problem × List Mark => grow p.1 p.2) encGrow encMarks := by
  let t := fst encGrow encMark
  let y := snd encGrow encMark
  let inner := fst encTarget encMark
  have query : ComputableInPolyTime (fun p : ((Problem × List Mark) × Mark) × Mark =>
      (p.1.1.1.1,p.2,p.1.2)) (encPair encTarget encMark) encQuery :=
    inner.fst'.fst'.fst'.prod ((snd encTarget encMark).prod inner.snd')
  have search : ComputableInPolyTime (fun p : (Problem × List Mark) × Mark =>
      p.1.2.any (fun a => adjacent p.1.1.1 a p.2)) encTarget encBool :=
    anyWithInput t.snd' (adjacent_poly.comp query)
  have selected := bool_or' (contains t.snd' y) search
  exact filterWithInput (encIn := encGrow) (encA := encMark)
    (list := fun p => states p.1) (test := fun p b =>
      p.2.contains b || p.2.any (fun a => adjacent p.1.1 a b))
    (states_poly.comp (fst encProblem encMarks)) selected

set_option maxHeartbeats 650000 in
theorem closure_poly :
    ComputableInPolyTime (fun p : Problem × List Mark => closure p.1 p.2) encGrow encMarks := by
  let problem := fst encProblem encMarks
  let start := snd encProblem encMarks
  have space := states_poly.comp problem
  have count : ComputableInPolyTime (fun p : Problem × List Mark => (states p.1).length) encGrow encUnary :=
    (length_list encMark).comp space
  let size (p : Problem × List Mark) := (encMarks p.2).length + (encMarks (states p.1)).length
  have cap : PolyBounded (fun p : Problem × List Mark => (encGrow p).length) size :=
    start.polyBounded_length.add space.polyBounded_length
  have shrinks (p : Problem) (seen : List Mark) : (encMarks (grow p seen)).length ≤ (encMarks (states p)).length :=
    length_encList_sublist encMark List.filter_sublist
  exact (iterateWith_spec (step := grow) problem count start grow_poly
    (fun p _ seen => (encMarks seen).length ≤ size p)
    (fun _ => Nat.le_add_right ..)
    (fun p _ seen _ _ => (shrinks p.1 seen).trans (Nat.le_add_left ..))
    (size := size) cap (fun _ _ _ _ h => h)).1

theorem anchored_poly : ComputableInPolyTime anchored encProblem encMarks :=
  closure_poly.comp (id'.prod (snd encEdges encMarks))

private theorem opposite_poly :
    ComputableInPolyTime (fun a : Mark => (a.1,!a.2)) encMark encMark :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

theorem conflict_poly : ComputableInPolyTime conflict encMarks encBool := by
  exact anyWithInput id' (contains (fst encMarks encMark) (opposite_poly.comp (snd encMarks encMark)))

set_option maxHeartbeats 650000 in
theorem selfConflict_poly : ComputableInPolyTime selfConflict encProblem encBool := by
  let mark := snd encProblem encMark
  have root := (fst encProblem encMark).prod (cons' mark (const []))
  exact anyWithInput states_poly (contains (closure_poly.comp root) (opposite_poly.comp mark))

end CanonicalResidual.ParityReach

#print axioms CanonicalResidual.ParityReach.closure_poly
#print axioms CanonicalResidual.ParityReach.selfConflict_poly
