import ResidualColourNeighbourhoodBoundary

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph Edge)
open CanonicalResidual.BinaryFrameMonomials (center_poly)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ParityElimination (ParityCNF ParityLiteral evalSupport parityEval encParityCNF encParityRow encParityLiteral)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (coloring_poly)

set_option maxRecDepth 18500
set_option maxHeartbeats 1400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev L := encList E
private abbrev H := encPair V L
private abbrev W := encPair V V
private abbrev D := GuardImplicationTable.encRows
private abbrev K := encPair V D
private abbrev P := encParityCNF
private abbrev R := encPair V P
private abbrev Q := encPair (encPair H V) V
private abbrev O := encOption R

private theorem boundary_root_poly : ComputableInPolyTime
    (fun p : GuardImplicationTable.Rows × List Nat × Nat => boundaryRoot p.1 p.2.1 p.2.2)
    (encPair D (encPair V N)) (encOption N) := by
  let T := encPair D (encPair V N)
  let p := fst T N
  let v := p.snd'.snd'
  let r := snd T N
  let reaches := GuardImplicationTable.path_poly.comp (p.fst'.prod
    ((v.prod (const true)).prod (r.prod (const true))))
  exact findWithInput (test := fun (p : GuardImplicationTable.Rows × List Nat × Nat) r =>
    GuardImplicationTable.path p.1 (p.2.2,true) (r,true)) (snd D (encPair V N)).fst' reaches

private theorem boundary_row_poly : ComputableInPolyTime
    (fun p : Cache × List Nat × Nat => boundaryRow p.1 p.2.1 p.2.2) (encPair K (encPair V N)) P := by
  let T := encPair K (encPair V N)
  let root := boundary_root_poly.comp ((fst K (encPair V N)).snd'.prod (snd K (encPair V N)))
  let p := fst T N
  let first := p.snd'.snd'
  let second := snd T N
  let names := cons' first (cons' second (const []))
  let positive := bool_xor.comp ((contains p.fst'.fst' first).prod (contains p.fst'.fst' second))
  let literal := names.prod positive
  let table := cons' (cons' literal (const (encOut := encParityRow) [])) (const (encOut := P) [])
  let row := (beq first second).ite (const (encOut := P) []) table
  exact optionElimWithInput (body := fun (p : Cache × List Nat × Nat) r =>
    if p.2.2 == r then [] else [[([p.2.2,r],p.1.1.contains p.2.2 + p.1.1.contains r)]])
    root (const (encOut := P) []) row

theorem boundary_rows_poly : ComputableInPolyTime
    (fun p : List Edge × List Nat × List Nat => boundaryRows p.1 p.2.1 p.2.2) (encPair L W) P := by
  let T := encPair K V
  let p := fst T N
  have row : ComputableInPolyTime (fun p : (Cache × List Nat) × Nat => boundaryRow p.1.1 p.1.2 p.2)
      (encPair T N) P := boundary_row_poly.comp (p.fst'.prod (p.snd'.prod (snd T N)))
  have scan : ComputableInPolyTime (fun p : Cache × List Nat => p.2.flatMap (boundaryRow p.1 p.2)) T P :=
    flatMapWithInput (f := fun (p : Cache × List Nat) (v : Nat) => boundaryRow p.1 p.2 v) (snd K V) row
  have routes : ComputableInPolyTime Batch.routes L D := Batch.components_poly.snd'
  let args := fst L W
  let names := snd L W
  have ready : ComputableInPolyTime (fun p : List Edge × List Nat × List Nat =>
      ((p.2.1,Batch.routes p.1),p.2.2)) (encPair L W) T :=
    (names.fst'.prod (routes.comp args)).prod names.snd'
  exact (scan.comp ready).of_enc_eq (fun _ => rfl)

private theorem selected_ports_poly : ComputableInPolyTime
    (fun p : List Nat × List Nat => p.1.filter p.2.contains) W V :=
  filterWithInput (test := fun (p : List Nat × List Nat) v => p.2.contains v) (fst V V)
    (contains (fst W N).snd' (snd W N))

private theorem free_ports_poly : ComputableInPolyTime (fun p : List Nat × List Nat => freePorts p.1 p.2) W V :=
  filterWithInput (test := fun (p : List Nat × List Nat) v => !p.2.contains v) (fst V V)
    (bool_not.comp (contains (fst W N).snd' (snd W N)))

private theorem valid_side_poly : ComputableInPolyTime (fun p : List Edge × List Nat => validSide p.1 p.2)
    (encPair L V) B := by
  let base := (fst (encPair L V) E).snd'
  let e := snd (encPair L V) E
  let opposite := ComputableInPolyTime.bne (contains base e.fst') (contains base e.snd')
  exact allWithInput (test := fun (p : List Edge × List Nat) (e : Edge) =>
    p.2.contains e.1 != p.2.contains e.2) (fst L V) opposite

theorem from_outside_poly : ComputableInPolyTime
    (fun p : (List Nat × List Nat) × List Edge => fromOutside p.1.1 p.1.2 p.2) (encPair W L) O := by
  let es := snd W L
  let bits := center_poly.comp (coloring_poly.comp es)
  let T := encPair W (encPair L V)
  let names := fst W (encPair L V)
  let cache := snd W (encPair L V)
  let output := selected_ports_poly.comp names
  let projected := boundary_rows_poly.comp (cache.fst'.prod (cache.snd'.prod (free_ports_poly.comp names)))
  let finish := (optionSome R).comp (output.prod projected)
  let decideFit := valid_side_poly.comp cache
  let ready := (fst W L).prod (es.prod bits)
  exact (decideFit.ite finish (const (encIn := T) (encOut := O) none)).comp ready

private theorem independent_poly : ComputableInPolyTime (fun p : List Edge × List Nat => independent p.1 p.2)
    (encPair L V) B := by
  let third := (fst (encPair L V) E).snd'
  let e := snd (encPair L V) E
  let good := bool_not.comp (bool_and' (contains third e.fst') (contains third e.snd'))
  exact allWithInput (test := fun (p : List Edge × List Nat) (e : Edge) =>
    !(p.2.contains e.1 && p.2.contains e.2)) (fst L V) good

private theorem outside_poly : ComputableInPolyTime
    (fun p : List Edge × List Nat => NeighbourhoodThird.outside p.1 p.2) (encPair L V) L := by
  let third := (fst (encPair L V) E).snd'
  let e := snd (encPair L V) E
  let keep := bool_and' (bool_not.comp (contains third e.fst')) (bool_not.comp (contains third e.snd'))
  exact filterWithInput (test := fun (p : List Edge × List Nat) (e : Edge) =>
    !p.2.contains e.1 && !p.2.contains e.2) (fst L V) keep

theorem summarize_poly : ComputableInPolyTime summarize Q O := by
  let p := fst (encPair H V) V
  let third := p.snd'
  let ports := snd (encPair H V) V
  let layer := p.fst'.snd'.prod third
  exact (independent_poly.comp layer).ite
    (from_outside_poly.comp ((ports.prod third).prod (outside_poly.comp layer))) (const none)

theorem summaries_poly : ComputableInPolyTime (fun p : Graph × List Nat => summaries p.1 p.2)
    (encPair H V) (encList R) := by
  let F := encPair H V
  let pair := fst F V
  let third := snd F V
  let prepare := (pair.fst'.prod third).prod pair.snd'
  let one := (ComputableInDegree.optionToList R).computableInPolyTime.comp (summarize_poly.comp prepare)
  let candidates := cons' (const (encOut := V) []) (NeighbourhoodThird.root_candidates_poly.comp (fst H V))
  exact (flatMapWithInput (f := fun (p : Graph × List Nat) third => (summarize ((p.1,third),p.2)).toList)
    candidates one).of_enc_eq (fun p => by
      simp only [summaries,List.filterMap_eq_flatMap_toList,Function.comp_apply])

private theorem bit_poly : ComputableInPolyTime (fun p : Word × Nat => wordBit p.1 p.2) (encPair W N) B := by
  let word := fst W N
  let v := snd W N
  exact bool_and' (bool_not.comp (contains word.fst' v)) (contains word.snd' v)

private theorem eval_literal_poly : ComputableInPolyTime
    (fun p : Word × ParityLiteral => evalSupport p.2.1 (wordBit p.1) == p.2.2) (encPair W encParityLiteral) B := by
  let T := encPair W encParityLiteral
  let bits := mapToBitsWithInput (f := fun (p : Word × ParityLiteral) (v : Nat) => wordBit p.1 v)
    (snd W encParityLiteral).fst' (bit_poly.comp ((fst T N).fst'.prod (snd T N)))
  exact beq (XORSAT.computableInPolyTime_sum.comp bits) (snd W encParityLiteral).snd'

private theorem eval_row_poly : ComputableInPolyTime
    (fun p : Word × List ParityLiteral => p.2.any fun l => evalSupport l.1 (wordBit p.1) == l.2)
    (encPair W encParityRow) B :=
  anyWithInput (test := fun (p : Word × List ParityLiteral) l => evalSupport l.1 (wordBit p.1) == l.2)
    (snd W encParityRow) (eval_literal_poly.comp ((fst (encPair W encParityRow) encParityLiteral).fst'.prod
      (snd (encPair W encParityRow) encParityLiteral)))

private theorem eval_rows_poly : ComputableInPolyTime
    (fun p : Word × ParityCNF => parityEval p.2 (wordBit p.1)) (encPair W P) B := by
  unfold parityEval
  exact allWithInput (test := fun (p : Word × ParityCNF) (row : List ParityLiteral) =>
    row.any fun l => evalSupport l.1 (wordBit p.1) == l.2)
    (snd W P) (eval_row_poly.comp ((fst (encPair W P) encParityRow).fst'.prod (snd (encPair W P) encParityRow)))

theorem check_fits_poly : ComputableInPolyTime (fun p : (List Nat × Summary) × Word => checkFits p.1.1 p.1.2 p.2)
    (encPair (encPair V R) W) B := by
  let T := encPair (encPair V R) W
  let p := fst T N
  let v := snd T N
  let agrees := beq (contains p.snd'.fst' v) (contains p.fst'.snd'.fst' v)
  let marks := allWithInput (test := fun (p : (List Nat × Summary) × Word) v =>
    p.2.1.contains v == p.1.2.1.contains v) (fst (encPair V R) W).fst' agrees
  let formula := eval_rows_poly.comp ((snd (encPair V R) W).prod (fst (encPair V R) W).snd'.snd')
  exact bool_and' marks formula

theorem admits_poly : ComputableInPolyTime (fun p : (Graph × List Nat) × Word => admits p.1.1 p.1.2 p.2)
    (encPair (encPair H V) W) B := by
  let T := encPair (encPair H V) W
  let p := fst T R
  let selected := (p.fst'.snd'.prod (snd T R)).prod p.snd'
  exact anyWithInput (test := fun (p : (Graph × List Nat) × Word) (report : Summary) => checkFits p.1.2 report p.2)
    (summaries_poly.comp (fst (encPair H V) W)) (check_fits_poly.comp selected)

#print axioms boundary_rows_poly
#print axioms summarize_poly
#print axioms summaries_poly
#print axioms check_fits_poly
#print axioms admits_poly

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary
