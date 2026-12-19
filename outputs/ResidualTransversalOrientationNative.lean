import ResidualTransversalOrientationShape
import ResidualHornPairNative

/-! Find, verify, and solve a binary orientation quotient directly from encoded clauses. -/
namespace CanonicalResidual.ConflictTransversal.Orientation

open CanonicalResidual.ConflictTransversal
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encNames := encList encNat
private abbrev encRows := encList encNames
private abbrev encEdge := encPair encNat encNat
private abbrev encEdges := encList encEdge
private abbrev encGraph := encInstance encNat
private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encAt := encPair encGraph encNat
private abbrev encTest := encPair encAt encNat

private theorem flatten_poly : ComputableInPolyTime (List.flatten (α := Nat)) encRows encNames := by
  simpa only [List.flatMap_id'] using
    (flatMapWithInput (f := fun (_ : List (List Nat)) r => r) (id' (encIn := encRows)) (snd encRows encNames))

private theorem vertices_poly : ComputableInPolyTime (fun g : Instance Nat => g.1.flatten) encGraph encNames :=
  flatten_poly.comp (fst encRows encEdges)

private theorem adjacent_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) => adjacent p.1 p.2.1 p.2.2)
    (encPair encEdges encEdge) encBool := by
  let es := fst encEdges encEdge
  let uv := snd encEdges encEdge
  exact bool_or' (contains es uv) (contains es (uv.snd'.prod uv.fst'))

private theorem used_poly : ComputableInPolyTime (fun p : Instance Nat × Nat => used p.1 p.2) encAt encBool :=
  contains (ComponentHall.computableInPolyTime_incident.comp (fst encGraph encNat).snd') (snd encGraph encNat)

private theorem close_poly : ComputableInPolyTime (fun p : Edges × Nat => close p.1 p.2) (encPair encEdges encNat) encNames := by
  let es := fst encEdges encNat
  have start := cons' (snd encEdges encNat) (const ([] : List Nat))
  have first := ComponentHall.computableInPolyTime_grow.comp (es.prod start)
  exact ComponentHall.computableInPolyTime_grow.comp (es.prod first)

private theorem root_poly : ComputableInPolyTime (fun p : Instance Nat × Nat => root p.1 p.2) encAt encNat := by
  let atVertex := fst encAt encNat
  let g := fst encGraph encNat
  have neighborhood := close_poly.comp (atVertex.fst'.snd'.prod atVertex.snd')
  have scan := contains neighborhood (snd encAt encNat)
  have test : ComputableInPolyTime
      (fun p : (Instance Nat × Nat) × Nat => (close p.1.1.2 p.1.2).contains p.2) encTest encBool :=
    scan.of_enc_eq (fun _ => rfl)
  have shortlist := filterWithInput (test := fun (p : Instance Nat × Nat) w => (close p.1.2 p.2).contains w)
    (vertices_poly.comp g) test
  have result := listHeadDWithInput shortlist (snd encGraph encNat)
  exact result.of_enc_eq (fun _ => rfl)

private theorem label_poly : ComputableInPolyTime (fun p : Instance Nat × Nat => label p.1 p.2) encAt encLit := by
  have key := (fst encGraph encNat).snd'.prod ((snd encGraph encNat).prod root_poly)
  have result := root_poly.prod (bool_not.comp (adjacent_poly.comp key))
  exact result.of_enc_eq (fun _ => rfl)

private theorem pair_poly : ComputableInPolyTime
    (fun p : (Instance Nat × Nat) × Nat => adjacent p.1.1.2 p.1.2 p.2 == oppositeSides p.1.1 p.1.2 p.2)
    encTest encBool := by
  let a := fst encAt encNat
  let v := snd encAt encNat
  let b := a.fst'.prod v
  have lu := label_poly.comp a
  have lv := label_poly.comp b
  have both := bool_and' (used_poly.comp a) (used_poly.comp b)
  have same := beq lu.fst' lv.fst'
  have different := bool_not.comp (beq lu.snd' lv.snd')
  have actual := adjacent_poly.comp (a.fst'.snd'.prod (a.snd'.prod v))
  exact beq actual (bool_and' (bool_and' both same) different)

theorem checked_poly : ComputableInPolyTime checked encGraph encBool := by
  have row := allWithInput (test := fun (p : Instance Nat × Nat) v =>
      adjacent p.1.2 p.2 v == oppositeSides p.1 p.2 v) (vertices_poly.comp (fst encGraph encNat)) pair_poly
  exact allWithInput (test := fun g u => g.1.flatten.all fun v =>
    adjacent g.2 u v == oppositeSides g u v) vertices_poly row

private theorem kept_poly : ComputableInPolyTime kept encGraph encRows := by
  let query := encPair encGraph encNames
  let p := fst query encNat
  have usedInRow := used_poly.comp (p.fst'.prod (snd query encNat))
  have row := allWithInput (test := fun (p : Instance Nat × List Nat) v => used p.1 v) (snd encGraph encNames) usedInRow
  exact filterWithInput (test := fun g B => B.all (used g)) (fst encRows encEdges) row

private theorem projected_poly : ComputableInPolyTime projected encGraph encCNF := by
  let query := encPair encGraph encNames
  have read := label_poly.comp ((fst query encNat).fst'.prod (snd query encNat))
  have row := mapWithInput (f := fun (p : Instance Nat × List Nat) v => label p.1 v)
    (snd encGraph encNames) (read.of_enc_eq (fun _ => rfl))
  exact mapWithInput (f := fun g B => (B.map (label g)).dedup) kept_poly
    ((AutarkyProfile.dedup_poly encLit).comp row)

theorem quotient_poly : ComputableInPolyTime quotient encGraph encCNF :=
  (filter (bool_not.comp HornPair.tautology_poly)).comp projected_poly

def runBinary (f : CNF Nat) : Option Bool :=
  if f.all LocalBinary.isBinary then some (TwoSAT.solve f) else none

private theorem runBinary_exact {f : CNF Nat} {b : Bool} (answered : runBinary f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases narrow : f.all LocalBinary.isBinary = true
  · have width : ∀ r ∈ f, r.length ≤ 2 := by simpa [LocalBinary.isBinary,List.all_eq_true] using narrow
    have same : TwoSAT.solve f = b := by simpa [runBinary,narrow] using answered
    rw [← same,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
    exact and_iff_right width
  · simp [runBinary,narrow] at answered

private theorem runBinary_poly : ComputableInPolyTime runBinary encCNF (encOption encBool) := by
  have row : ComputableInPolyTime LocalBinary.isBinary encRow encBool :=
    unary_le' (length_list encLit) (const 2)
  have width := allWithInput (test := fun (_ : CNF Nat) r => LocalBinary.isBinary r) id'
    (row.comp (snd encCNF encRow))
  exact width.ite ((optionSome encBool).comp TwoSAT.computableInPolyTime_solve) (const none)

def tryGraph (g : Instance Nat) : Option Bool := if checked g then runBinary (quotient g) else none

theorem tryGraph_exact {g : Instance Nat} {b : Bool} (answered : tryGraph g = some b) :
    b = true ↔ HasTransversal g := by
  by_cases sound : checked g = true
  · exact (runBinary_exact (by simpa [tryGraph,sound] using answered)).trans (quotient_exact sound)
  · simp [tryGraph,sound] at answered

theorem tryGraph_poly : ComputableInPolyTime tryGraph encGraph (encOption encBool) :=
  checked_poly.ite (runBinary_poly.comp quotient_poly) (const none)

def tryRaw (f : CNF Nat) : Option Bool := (decode f).elim none tryGraph

theorem tryRaw_of_square {f : CNF Nat} {g : Instance Nat} (read : decode f = some g) (shape : Squares.SquareComponents g)
    (width : ∀ r ∈ quotient g, r.length ≤ 2) : tryRaw f = some (TwoSAT.solve (quotient g)) := by
  have narrow : (quotient g).all LocalBinary.isBinary = true := by
    simpa [List.all_eq_true,LocalBinary.isBinary] using width
  simp [tryRaw,read,tryGraph,checked_of_squares g shape,runBinary,narrow]

theorem tryRaw_exact {f : CNF Nat} {b : Bool} (answered : tryRaw f = some b) : b = true ↔ f.Satisfiable := by
  cases read : decode f with
  | none => simp [tryRaw,read] at answered
  | some g => exact (tryGraph_exact (by simpa [tryRaw,read] using answered)).trans (decode_exact read)

theorem tryRaw_poly : ComputableInPolyTime tryRaw encCNF (encOption encBool) :=
  optionElimWithInput (body := fun (_ : CNF Nat) g => tryGraph g) decode_poly (const none)
    (tryGraph_poly.comp (snd encCNF encGraph))

def solve (f : CNF Nat) : Option Bool := (tryRaw f).elim (ComponentHall.solve f) some

theorem solve_exact {f : CNF Nat} {b : Bool} (answered : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases h : tryRaw f with
  | none => exact ComponentHall.solve_exact (by simpa [solve,h] using answered)
  | some yes =>
    have same : yes = b := by simpa [solve,h] using answered
    rw [← same]
    exact tryRaw_exact h

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption encBool) :=
  optionElimWithInput (body := fun (_ : CNF Nat) b => some b) tryRaw_poly ComponentHall.solve_poly
    ((optionSome encBool).comp (snd encCNF encBool))

def pairedPositive : Instance Nat := ([[0,4,5],[1,2,3],[6,8,9],[7,10,11]],threeSquares)

def coupledTernary : Instance Nat := ([[0,4,8],[1,5,9],[2,6,10],[3,7,11]],threeSquares)

set_option maxRecDepth 4096 in
theorem threeSquares_decided : (quotient (fourBlocks,threeSquares)).length = 4 ∧
    ((quotient (fourBlocks,threeSquares)).all LocalBinary.isBinary = true) ∧
    tryRaw (formula (fourBlocks,threeSquares)) = some false := by decide

set_option maxRecDepth 4096 in
theorem pairedPositive_decided : (quotient pairedPositive).length = 3 ∧
    ((quotient pairedPositive).all LocalBinary.isBinary = true) ∧
    tryRaw (formula pairedPositive) = some true := by decide

theorem coupledTernary_remains : checked coupledTernary = true ∧
    (quotient coupledTernary).all LocalBinary.isBinary = false ∧ tryRaw (formula coupledTernary) = none := by decide

end CanonicalResidual.ConflictTransversal.Orientation

#print axioms CanonicalResidual.ConflictTransversal.Orientation.checked_poly
#print axioms CanonicalResidual.ConflictTransversal.Orientation.quotient_poly
#print axioms CanonicalResidual.ConflictTransversal.Orientation.tryRaw_of_square
#print axioms CanonicalResidual.ConflictTransversal.Orientation.solve_exact
#print axioms CanonicalResidual.ConflictTransversal.Orientation.solve_poly
#print axioms CanonicalResidual.ConflictTransversal.Orientation.threeSquares_decided
#print axioms CanonicalResidual.ConflictTransversal.Orientation.pairedPositive_decided
#print axioms CanonicalResidual.ConflictTransversal.Orientation.coupledTernary_remains
