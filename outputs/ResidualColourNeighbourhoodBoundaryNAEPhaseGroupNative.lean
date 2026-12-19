import ResidualColourNeighbourhoodBoundaryNAEPhaseGroupSolve

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.PhaseGroups

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut
open WedgeContraction (Wedge)
open WedgeContraction.PairFusion (Code Tag Pin newPin normalize_poly)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open ColourApexFold (Graph)

set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev H := encPair V (encList E)
private abbrev L := encPair N B
private abbrev S := encPair L (encPair L L)
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev W := encPair N E
private abbrev D := encPair B B
private abbrev Ds := encList D
private abbrev T := encPair W D
private abbrev Ts := encList T
private abbrev P := encPair E B
private abbrev K := encPair W Ds
private abbrev O := encOption B

private theorem read_triple_poly : ComputableInPolyTime readTriple R S :=
  (EUThreeSAT.computableInPolyTime_literalAt 0).prod
    ((EUThreeSAT.computableInPolyTime_literalAt 1).prod (EUThreeSAT.computableInPolyTime_literalAt 2))

private theorem tags_poly : ComputableInPolyTime tags C Ts := map (normalize_poly.comp read_triple_poly)

private theorem scopes_poly : ComputableInPolyTime scopes Ts (encList W) :=
  (AutarkyProfile.dedup_poly W).comp (map (fst W D))

private theorem codes_poly : ComputableInPolyTime (fun p : List Tag × Wedge => codes p.1 p.2)
    (encPair Ts W) Ds := by
  let state := fst (encPair Ts W) T
  let t := snd (encPair Ts W) T
  let matching := filterWithInput (test := fun (p : List Tag × Wedge) t => t.1 == p.2)
    (fst Ts W) (beq t.fst' state.snd')
  exact (AutarkyProfile.dedup_poly D).comp ((map (snd W D)).comp matching)

private theorem paired_singleton_poly : ComputableInPolyTime (fun p : Wedge × Code => paired [codeRow p.1 p.2]) T C := by
  let w := fst W D
  let code := snd W D
  let x := w.fst'
  let y := w.snd'.fst'
  let z := w.snd'.snd'
  let first := (x.prod (const (encOut := B) false)).prod ((y.prod code.fst').prod (z.prod code.snd'))
  let second := (x.prod (const (encOut := B) true)).prod
    ((y.prod (bool_not.comp code.fst')).prod (z.prod (bool_not.comp code.snd')))
  let row := cons' (fst L (encPair L L))
    (cons' ((snd L (encPair L L)).fst') (cons' ((snd L (encPair L L)).snd') (const (encOut := R) [])))
  exact cons' (row.comp first) (cons' (row.comp second) (const []))

private theorem parity_rows_poly : ComputableInPolyTime parityRows P C := by
  let x := (fst E B).fst'
  let y := (fst E B).snd'
  let bit := snd E B
  let first := cons' (x.prod (const false)) (cons' (y.prod (bool_not.comp bit)) (const (encOut := R) []))
  let next := cons' (x.prod (const true)) (cons' (y.prod bit) (const (encOut := R) []))
  exact cons' first (cons' next (const []))

private theorem pin_poly :
    ComputableInPolyTime (fun p : Wedge × (Code × Code) => newPin p.1 p.2.1 p.2.2)
      (encPair W (encPair D D)) P := by
  let w := fst W (encPair D D)
  let u := (snd W (encPair D D)).fst'
  let v := (snd W (encPair D D)).snd'
  let first := (w.fst'.prod w.snd'.fst').prod (bool_not.comp u.fst')
  let second := (w.fst'.prod w.snd'.snd').prod (bool_not.comp u.snd')
  let cross := (w.snd'.fst'.prod w.snd'.snd').prod (bool_not.comp (bool_xor.comp u))
  exact (beq u.fst' v.fst').ite first ((beq u.snd' v.snd').ite second cross)

private theorem nth_code_poly (i : Nat) :
    ComputableInPolyTime (fun cs : List Code => cs.getD i (false,false)) Ds D :=
  listGetDWithInput (id' (encIn := Ds)) (const (encOut := encUnary) i) (false,false)

theorem emit_poly : ComputableInPolyTime (fun p : Wedge × List Code => emit p.1 p.2) K C := by
  let w := fst W Ds
  let cs := snd W Ds
  let size := (length_list_binary D).comp cs
  let u := (nth_code_poly 0).comp cs
  let v := (nth_code_poly 1).comp cs
  let e := (nth_code_poly 2).comp cs
  let singleton := paired_singleton_poly.comp (w.prod u)
  let two := parity_rows_poly.comp (pin_poly.comp (w.prod (u.prod v)))
  let extra := parity_rows_poly.comp (pin_poly.comp (w.prod (u.prod e)))
  let three := listAppend' two extra
  let tail := (beq size (const 3)).ite three (const [[]])
  exact ((listIsEmpty' D).comp cs).ite (const []) ((beq size (const 1)).ite singleton ((beq size (const 2)).ite two tail))

theorem compile_poly : ComputableInPolyTime compile C C := by
  let ts := fst Ts W
  let w := snd Ts W
  have make : ComputableInPolyTime (fun p : List Tag × Wedge => emit p.2 (codes p.1 p.2)) (encPair Ts W) C :=
    emit_poly.comp (w.prod codes_poly)
  have groups : ComputableInPolyTime (fun ts : List Tag => (scopes ts).flatMap (fun w => emit w (codes ts w))) Ts C :=
    flatMapWithInput (f := fun (ts : List Tag) w => emit w (codes ts w)) scopes_poly make
  exact groups.comp tags_poly

private theorem after_anchor_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => afterAnchor p.1 p.2) (encPair C N) O :=
  FactoredPhase.evalPhase_poly.comp (CanonicalResidual.TwoTerminal.restrict_poly.comp
    ((fst C N).prod ((snd C N).prod (const true))))

private theorem try_anchors_poly : ComputableInPolyTime tryAnchors C O :=
  findSome_poly (offer := afterAnchor) (CNF.computableInPolyTime_distinctVars N) after_anchor_poly

private theorem alternate_poly {A : Type} {e : A ↪ List Bool} {f g : A → Option Bool}
    (first : ComputableInPolyTime f e O) (next : ComputableInPolyTime g e O) :
    ComputableInPolyTime (fun a => (f a).orElse (fun _ => g a)) e O :=
  (optionElimWithInput (body := fun (_ : A) b => some b) first next
    ((optionSome B).comp (snd e B))).of_enc_eq (fun a => by cases f a <;> simp)

theorem solve_source_poly : ComputableInPolyTime solveSource C O :=
  alternate_poly Recovery.solve_source_poly
    ((alternate_poly FactoredPhase.evalPhase_poly try_anchors_poly).comp compile_poly)

theorem solve_graph_poly : ComputableInPolyTime solveGraph H O :=
  (optionElimWithInput (body := fun (_ : Graph) f => solveSource f) recover_poly
    (const (encOut := O) none) (solve_source_poly.comp (snd H C))).of_enc_eq (fun g => by
      cases h : recover g <;> simp [solveGraph,h])

theorem solve_cnf_poly : ComputableInPolyTime solveCNF C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => solveGraph g) (read_colour_graph_poly.comp parity_source_poly)
    (const (encOut := O) none) (solve_graph_poly.comp (snd C H))).of_enc_eq (fun f => by
      cases h : readColourGraph (paritySource f) <;> simp [solveCNF,h])

#print axioms emit_poly
#print axioms compile_poly
#print axioms solve_source_poly
#print axioms solve_cnf_poly

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.PhaseGroups
