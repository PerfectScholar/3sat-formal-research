import ResidualColourNeighbourhoodBoundaryJoin

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ParityElimination (ParityLiteral encParityLiteral encParityRow encParityCNF)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (key_poly)
open AffineRows (Equations encEqn encSystem)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream
  (Table encTable encEntry)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded
open NeighbourhoodBoundary.Affine (portRows parityRow encodeSummary)

set_option maxRecDepth 18500
set_option maxHeartbeats 1450000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev V := encList N
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev E := encPair N N
private abbrev L := encList E
private abbrev H := encPair V L
private abbrev A := encPair H V
private abbrev G := encSystem
private abbrev T := encTable
private abbrev U := encList T
private abbrev R := encPair G B
private abbrev RS := encList R
private abbrev S := encPair V encParityCNF
private abbrev O := encOption B

private theorem port_rows_poly : ComputableInPolyTime (fun p : List Nat × Nat => portRows p.1 p.2)
    (encPair V N) G := by
  let v := snd V N
  let kind := contains (fst V N) v
  let low := (key_poly 1).comp v
  let high := (key_poly 2).comp v
  let lowFalse := AffineClauseLearning.pin_poly.comp (low.prod (const (encOut := B) false))
  let highTrue := AffineClauseLearning.pin_poly.comp (high.prod (const (encOut := B) true))
  let highFalse := AffineClauseLearning.pin_poly.comp (high.prod (const (encOut := B) false))
  let empty := const (encIn := encPair V N) (encOut := G) []
  exact kind.ite (cons' highTrue (cons' lowFalse empty)) (cons' highFalse empty)

private theorem parity_row_poly : ComputableInPolyTime parityRow encParityRow encEqn := by
  let l := headD (encA := encParityLiteral) (encL := encParityRow) ([],true)
  let bits := (map (key_poly 1)).comp l.fst'
  exact encAffineEquation_mk_polyTime N bits l.snd'

theorem encode_summary_poly : ComputableInPolyTime
    (fun p : List Nat × Summary => encodeSummary p.1 p.2) (encPair V S) G := by
  let g := fst (encPair V S) N
  let v := snd (encPair V S) N
  let clauses := flatMapWithInput (f := fun (p : List Nat × Summary) (v : Nat) => portRows p.2.1 v)
    (fst V S) (port_rows_poly.comp (g.snd'.fst'.prod v))
  let equations := (map parity_row_poly).comp (snd V S).snd'
  exact listAppend' clauses equations

private theorem from_systems_poly : ComputableInPolyTime fromSystems (encList G) T :=
  map ((id' (encIn := G)).prod (const (encOut := I) (1 : Int)))

theorem site_table_poly : ComputableInPolyTime siteTable A T := by
  let site := fst A S
  let report := snd A S
  let systems := mapWithInput (f := fun (site : Site) (r : Summary) => encodeSummary site.2 r)
    summaries_poly (encode_summary_poly.comp (site.snd'.prod report))
  exact from_systems_poly.comp systems

private theorem condition_poly : ComputableInPolyTime (fun p : Equations × Table => condition p.1 p.2)
    (encPair G T) T := by
  let base := (fst (encPair G T) encEntry).fst'
  let item := snd (encPair G T) encEntry
  exact mapWithInput (f := fun (p : Equations × Table) (e : Equations × Int) => (p.1 ++ e.1,e.2))
    (snd G T) ((listAppend' base item.fst').prod item.snd')

theorem compress_poly : ComputableInPolyTime compress T R := by
  let A := encPair T G
  let original := fst A I
  let weight := snd A I
  let args := (snd T G).prod (fst T G)
  let cached := (id' (encIn := A)).prod (anchorWeight_poly.comp args)
  let correction := original.snd'.prod (intBin_neg.comp weight)
  let errorTable := listAppend' original.fst' (cons' correction (const (encOut := T) []))
  let test := intBin_isZero.comp (energy_poly.comp errorTable)
  have branch : ComputableInPolyTime (fun p : Table × Equations =>
      (p.2,energy (errorTerms (p.2,p.1)) == 0)) A R :=
    (original.snd'.prod test).comp cached
  exact (optionElimWithInput (body := fun (t : Table) H => (H,energy (errorTerms (H,t)) == 0))
    Support.hull_poly (const (encOut := R) (Envelope.impossible,true)) branch).of_enc_eq
    (fun t => by unfold compress; cases Support.hull t <;> rfl)

private theorem common_base_poly : ComputableInPolyTime commonBase U G :=
  flatMapWithInput (f := fun (_ : List Table) (t : Table) => Envelope.join t) (id' (encIn := U))
    (Envelope.join_poly.comp (snd U T))

private theorem refine_poly : ComputableInPolyTime (fun p : Equations × List Table => refine p.1 p.2)
    (encPair G U) RS := by
  let p := fst (encPair G U) T
  let table := snd (encPair G U) T
  let step := compress_poly.comp (condition_poly.comp (p.fst'.prod table))
  exact mapWithInput (f := fun (p : Equations × List Table) (t : Table) => compress (condition p.1 t))
    (snd G U) step

private theorem joined_poly : ComputableInPolyTime (fun p : Equations × List Report => joined p.1 p.2)
    (encPair G RS) G := by
  let rows := flatMapWithInput (f := fun (_ : List Report) (r : Report) => r.1)
    (id' (encIn := RS)) (snd RS R).fst'
  exact listAppend' (fst G RS) (rows.comp (snd G RS))

theorem from_base_poly : ComputableInPolyTime (fun p : Equations × List Table => fromBase p.1 p.2)
    (encPair G U) O := by
  let boolCheck := XORSAT.computableInPolyTime_solve
  let reports := snd G RS
  let complete := allWithInput (test := fun (_ : Equations × List Report) (r : Report) => r.2)
    reports (snd (encPair G RS) R).snd'
  let yes := complete.ite (const (encOut := O) (some true)) (const (encOut := O) none)
  let finalize := (boolCheck.comp joined_poly).ite yes (const (encOut := O) (some false))
  let frame := (fst G U).prod refine_poly
  exact (boolCheck.comp (fst G U)).ite (finalize.comp frame) (const (encOut := O) (some false))

theorem solve_tables_poly : ComputableInPolyTime solveTables U O :=
  from_base_poly.comp (common_base_poly.prod (id' (encIn := U)))

theorem solve_poly : ComputableInPolyTime solve (encList A) O :=
  solve_tables_poly.comp (map site_table_poly)

#print axioms encode_summary_poly
#print axioms compress_poly
#print axioms solve_tables_poly
#print axioms solve_poly

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join
