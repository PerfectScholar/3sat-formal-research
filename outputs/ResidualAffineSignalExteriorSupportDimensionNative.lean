import ResidualAffineSignalExteriorSupportDimensionRun

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Dimension

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin
open FreeProjection (Formula)
open TwoTerminal (Names)
open Triangle (Edges Palette)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (coloring_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pivot (drop)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Components (drop_poly pivot_poly)
open BinaryFrameMonomials (center_poly)

set_option maxRecDepth 7600
set_option maxHeartbeats 4600000

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev Es := encList (encPair N N)
private abbrev P := encPair (encOption N) V
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev S := encPair C Es
private abbrev O := encOption B
private abbrev PlanEncoding := encPair S P
private abbrev QueryEncoding := encPair PlanEncoding N

theorem layout_poly : ComputableInPolyTime layout Es (encOption P) := by
  let keep := (const (encOut := encOption N) none).prod (center_poly.comp coloring_poly)
  let v := snd Es N
  let removed := drop_poly.comp ((fst Es N).prod (cons' v (const (encOut := V) [])))
  let extend := ((optionSome N).comp v).prod (center_poly.comp (coloring_poly.comp removed))
  exact (TwoSAT.computableInPolyTime_solve.comp coloring_poly).ite ((optionSome P).comp keep)
    (optionMapWithInput (f := fun es x => (some x,BinaryFrameMonomials.center
      (Probe.SharedSeedConsequences.Search.PairCover.coloring (drop es [x])))) pivot_poly extend)

theorem colourNumber_poly : ComputableInPolyTime (fun q : Palette × Nat => colourNumber q.1 q.2) (encPair P N) N := by
  let palette := fst P N
  let node := snd P N
  let isApex := beq palette.fst' ((optionSome N).comp node)
  let side := contains palette.snd' node
  exact isApex.ite (const 2) (side.ite (const 1) (const 0))

namespace Run

theorem packedQuery_poly : ComputableInPolyTime packedQuery QueryEncoding M := by
  let up := fst PlanEncoding N
  let ns := Wires.boundary_poly.comp up.fst'
  let arg := fst QueryEncoding N
  let colour := colourNumber_poly.comp (arg.fst'.snd'.prod (snd QueryEncoding N))
  let found := beq colour arg.snd'
  let active := filterWithInput (test := fun (qi : Plan × Nat) x => colourNumber qi.1.2 x == qi.2) ns found
  let row := encAffineEquation_mk_polyTime N active (const true)
  exact (cons' row (const (encOut := G) [])).prod up.fst'.fst'

theorem probe_poly : ComputableInPolyTime probe QueryEncoding B :=
  optionGetDWithInput ((AffineRelativeBasis.solveRank_poly 1).comp packedQuery_poly) (const false)

theorem decidePlan_poly : ComputableInPolyTime decidePlan PlanEncoding B :=
  anyConst (List.range 3) (fun i _ => probe_poly.comp (id'.prod (const i)))

theorem solve_poly : ComputableInPolyTime solve S O :=
  Wires.ready_poly.ite (optionMapWithInput (f := fun q p => decidePlan (q,p))
    (layout_poly.comp Triangle.Wired.graph_poly) decidePlan_poly) (const none)

theorem run_poly : ComputableInPolyTime run M O :=
  (optionElimWithInput (body := fun (_ : State) q => solve q) WireEntry.recognize_poly (const none)
    (solve_poly.comp (snd M S))).of_enc_eq (fun s => by cases chosen : WireEntry.recognize s <;> simp [run,chosen])

theorem solveState_poly (k rank : Nat) : ComputableInPolyTime (solveState k rank) M O :=
  BinaryTorsoPath.Mixed.orElse_poly run_poly (OneSignal.solve_poly k rank)

theorem solveSignals_poly (k rank : Nat) :
    ComputableInPolyTime (solveSignals k rank) (encCNFOver (encList encNat)) O :=
  (solveState_poly k rank).comp CanonicalResidual.AffineSignalProjection.Dependence.compile_poly

end Run
end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Dimension
