import ResidualHornSharedProductFactoredTransversalTriangleForestComponentPin
import ResidualHornSharedProductFactoredTransversalTriangleForestComponentsNative
import ResidualPhaseChoiceMatchingPivotNative
import ResidualProbeNative
import ResidualBinaryTorsoPathActual

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule.Components.Pin

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier (pad)
open CanonicalResidual.ProjectionWidth.ChoicePair.MatchingPivot (summarize_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 5500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev S := encList N
private abbrev Ss := encList S
private abbrev O := encOption B
private abbrev Os := encList O
private abbrev Q := encPair C N
private abbrev H := encPair Q Ss

private theorem route_lit_poly :
    ComputableInPolyTime (fun p : Nat × Literal Nat => routeLit p.1 p.2) (encPair N L) L := by
  let lit := snd N L
  exact lit.fst'.prod (bool_or' lit.snd' (beq lit.fst' (fst N L)))

theorem route_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => route p.1 p.2) Q C := by
  let row := encPair Q R
  let inner := mapWithInput (f := fun (p : (CNF Nat × Nat) × Clause Nat) l => routeLit p.1.2 l)
    (snd Q R) (route_lit_poly.comp ((fst row L).fst'.snd'.prod (snd row L)))
  exact mapWithInput (f := fun (p : CNF Nat × Nat) r => r.map (routeLit p.2)) (fst C N) inner

theorem layout_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => layout p.1 p.2) Q Ss :=
  parts_poly.comp route_poly

private theorem pad_poly : ComputableInPolyTime pad R R := by
  have head := headD (encA := L) (encL := R) ((0,false) : Literal Nat)
  have one := cons' head id'
  have two := cons' head one
  let size := length_list L
  have run := (beq size (const 1)).ite two ((beq size (const 2)).ite one id')
  exact run.of_enc_eq (fun r => by simp [pad,beq_iff_eq])

theorem decide_restricted_poly : ComputableInPolyTime decideRestricted C O :=
  Probe.emptyRow_poly.ite (const (some false)) (Schedule.solve_poly.comp (map pad_poly))

private theorem decide_piece_poly (b : Bool) :
    ComputableInPolyTime (fun p : (CNF Nat × Nat) × Scope => decidePiece p.1.1 p.1.2 b p.2)
      (encPair Q S) O := by
  let q := fst Q S
  let extracted := piece_poly.comp (q.fst'.prod (snd Q S))
  exact decide_restricted_poly.comp ((Probe.restrictAt_poly b).comp (extracted.prod q.snd'))

theorem run_layout_poly (b : Bool) :
    ComputableInPolyTime (fun p : (CNF Nat × Nat) × List Scope => runLayout p.1.1 p.1.2 b p.2) H O := by
  let run := (decide_piece_poly b).comp ((fst H S).fst'.prod (snd H S))
  exact merge_poly.comp (mapWithInput (f := fun (p : (CNF Nat × Nat) × List Scope) ns =>
    decidePiece p.1.1 p.1.2 b ns) (snd Q Ss) run)

attribute [local irreducible] layout runLayout tryPin Schedule.solve solvePiece

theorem try_pin_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => tryPin p.1 p.2) Q O := by
  have shared : ComputableInPolyTime (fun p : CNF Nat × Nat => (p,layout p.1 p.2)) Q H :=
    (id' (encIn := Q)).prod layout_poly
  have replies : ComputableInPolyTime (fun p : (CNF Nat × Nat) × List Scope =>
      [runLayout p.1.1 p.1.2 false p.2,runLayout p.1.1 p.1.2 true p.2]) H Os :=
    cons' (run_layout_poly false) (cons' (run_layout_poly true) (const (encOut := Os) []))
  exact ((summarize_poly.comp replies).comp shared).of_enc_eq (fun _ => by
    rw [tryPin]
    rfl)

theorem solve_piece_poly : ComputableInPolyTime solvePiece C O := by
  have search : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars.findSome? (tryPin f)) C O :=
    findSome_poly (offer := tryPin) (CNF.computableInPolyTime_distinctVars N) try_pin_poly
  exact (BinaryTorsoPath.Mixed.orElse_poly Schedule.solve_poly search).of_enc_eq
    (fun _ => by rw [solvePiece])

theorem solve_poly : ComputableInPolyTime solve C O := by
  let localReplies := mapWithInput (f := fun f ns => solvePiece (piece f ns))
    parts_poly (solve_piece_poly.comp piece_poly)
  exact width_check_poly.ite (merge_poly.comp localReplies) (const none)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule.Components.Pin
