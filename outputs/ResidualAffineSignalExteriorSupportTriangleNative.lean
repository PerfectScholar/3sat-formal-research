import ResidualAffineSignalExteriorSupportTriangleWires
import ResidualAffineSignalExteriorSupportWireEntryNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Triangle

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open FreeProjection (Formula)
open TwoTerminal (Names)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (adjacent coloring_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pivot (drop pivot)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Components (drop_poly pivot_poly)
open BinaryFrameMonomials (center_poly)

set_option maxRecDepth 7500
set_option maxHeartbeats 4200000

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev D := encPair Es N
private abbrev P := encPair (encOption N) V
private abbrev OP := encOption P
private abbrev K := encPair B B
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev S := encPair C Es
private abbrev O := encOption B

private theorem adjacent_poly : ComputableInPolyTime (fun p : Edges × Edge => adjacent p.1 p.2.1 p.2.2)
    (encPair Es E) B := by
  let es := fst Es E
  let pair := snd Es E
  exact bool_or' (contains es pair) (contains es (pair.snd'.prod pair.fst'))

private theorem removed_poly : ComputableInPolyTime (fun q : Edges × Nat => drop q.1 [q.2]) D Es :=
  drop_poly.comp ((fst Es N).prod (cons' (snd Es N) (const (encOut := V) [])))

theorem apexTriangle_poly : ComputableInPolyTime apexTriangle D B := by
  let root := fst D E
  let pair := snd D E
  let incident {endpoint : (Edges × Nat) × Edge → Nat}
      (cost : ComputableInPolyTime endpoint (encPair D E) N) :
      ComputableInPolyTime (fun p => adjacent p.1.1 p.1.2 (endpoint p)) (encPair D E) B :=
    adjacent_poly.comp (root.fst'.prod (root.snd'.prod cost))
  have first := incident pair.fst'
  have second := incident pair.snd'
  have both := bool_and' first second
  exact anyWithInput removed_poly both

theorem fromPivot_poly : ComputableInPolyTime fromPivot D OP := by
  let apex := (optionSome N).comp (snd Es N)
  let colours := center_poly.comp (coloring_poly.comp removed_poly)
  exact apexTriangle_poly.ite (const none) ((optionSome P).comp (apex.prod colours))

theorem paint_poly : ComputableInPolyTime paint Es OP := by
  let normal := coloring_poly
  let plain := (optionSome P).comp ((const (encOut := encOption N) none).prod (center_poly.comp normal))
  let alternative := optionElimWithInput (body := fun es v => fromPivot (es,v)) pivot_poly (const none) fromPivot_poly
  exact ((TwoSAT.computableInPolyTime_solve.comp normal).ite plain alternative).of_enc_eq (fun es => by
    cases selected : pivot es <;> simp [paint,selected])

theorem code_poly : ComputableInPolyTime (fun q : Palette × Nat => code q.1 q.2) (encPair P N) K := by
  let p := fst P N
  let v := snd P N
  let owns := beq p.fst' ((optionSome N).comp v)
  let atRight := contains p.snd' v
  exact owns.ite (const (true,true)) ((bool_not.comp atRight).prod atRight)

namespace Wired

theorem graph_poly : ComputableInPolyTime graph S Es :=
  edges_poly.comp ((fst C Es).prod Wires.boundary_poly)

theorem build_poly : ComputableInPolyTime build (encPair S P) M := by
  let input := fst S P
  let colours := snd S P
  let names := Wires.boundary_poly.comp input
  let context := fst (encPair S P) N
  let eval := code_poly.comp (context.snd'.prod (snd (encPair S P) N))
  let left := filterWithInput (test := fun (p : Wires.Source × Palette) v => (code p.2 v).1) names eval.fst'
  let right := filterWithInput (test := fun (p : Wires.Source × Palette) v => (code p.2 v).2) names eval.snd'
  let local_ := Wires.emit_poly.comp ((Wires.signals_poly.comp input).prod (left.prod right))
  exact local_.fst'.prod (listAppend' input.fst' local_.snd')

theorem compile_poly : ComputableInPolyTime compile S (encOption M) :=
  Wires.ready_poly.ite (optionMapWithInput (f := fun q p => build (q,p)) (paint_poly.comp graph_poly) build_poly) (const none)

theorem solve_poly : ComputableInPolyTime solve S O := by
  let finish := (AffineRelativeBasis.solveRank_poly 2).comp (snd S M)
  exact (optionElimWithInput (body := fun (_ : Wires.Source) t => AffineRelativeBasis.solveRank 2 t)
    compile_poly (const none) finish).of_enc_eq (fun q => by cases chosen : compile q <;> simp [solve,chosen])

theorem run_poly : ComputableInPolyTime run M O :=
  (optionElimWithInput (body := fun (_ : State) q => solve q) WireEntry.recognize_poly (const none)
    (solve_poly.comp (snd M S))).of_enc_eq (fun s => by cases chosen : WireEntry.recognize s <;> simp [run,chosen])

theorem solveState_poly (k rank : Nat) : ComputableInPolyTime (solveState k rank) M O :=
  BinaryTorsoPath.Mixed.orElse_poly run_poly (OneSignal.solve_poly k rank)

theorem solveSignals_poly (k rank : Nat) :
    ComputableInPolyTime (solveSignals k rank) (encCNFOver (encList encNat)) O :=
  (solveState_poly k rank).comp CanonicalResidual.AffineSignalProjection.Dependence.compile_poly

end Wired
end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Triangle
