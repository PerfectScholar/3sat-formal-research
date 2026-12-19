import ResidualAffineSharedSplitObstruction
import ResidualLinearPacketSyndromeWedgeBinaryReadoutNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Readout.AffineSplit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn)
open CanonicalResidual.AffineSharedElimination
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.BinaryReadout
  (widthCheck_poly)
open scoped Cslib.Complexity.XORSAT.Dense

set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev D := XORSAT.Dense.encSystem
private abbrev R := XORSAT.Dense.encRow
private abbrev T := encList (encOption R)
private abbrev J := encPair G G
private abbrev I := encPair G E
private abbrev Prepared := (List Nat × Tape) × XORSAT.Dense.System
private abbrev K := encPair (encPair Ns T) D

def prepare (p : Batch) : Prepared := ((names p,(shared p).1),(pack p).2.2)

def profiles (p : Batch) : List (List Nat) :=
  let prepared := prepare p
  prepared.2.map (fun r => support prepared.1.1 (replay prepared.1.2 r).coeffs)

theorem profiles_exact (p : Batch) : profiles p = p.2.map (freeSupport p) := by
  unfold profiles prepare freeSupport reduced
  conv_lhs => rw [show (pack p).2.2 = p.2.map (rowAt p) from by rw [pack_eq]]
  exact List.map_map

theorem names_poly : ComputableInPolyTime names J Ns :=
  AffineRows.labels_poly.comp (listAppend' (fst G G) (snd G G))

theorem shared_poly : ComputableInPolyTime shared J (encPair T B) := by
  let data := encPair encUnary (encPair D D)
  let ready := (fst encUnary (encPair D D)).prod (snd encUnary (encPair D D)).fst'
  exact (scan_poly.comp ready).comp pack_poly

theorem prepare_poly : ComputableInPolyTime prepare J K :=
  (names_poly.prod shared_poly.fst').prod pack_poly.snd'.snd'

private theorem coeffs_poly : ComputableInPolyTime (fun r : XORSAT.Dense.Row => r.coeffs) R encBits := by
  fun_prop

theorem profiles_poly : ComputableInPolyTime profiles J (encList Ns) := by
  let fields := (fst K R).fst'
  let r := snd K R
  let reduced := replay_poly.comp (fields.snd'.prod r)
  have read := support_poly.comp (fields.fst'.prod (coeffs_poly.comp reduced))
  have rows := mapWithInput (f := fun (p : Prepared) (r : XORSAT.Dense.Row) =>
    support p.1.1 (replay p.1.2 r).coeffs) (snd (encPair Ns T) D) read
  exact rows.comp prepare_poly

private theorem vars_poly : ComputableInPolyTime (fun e : Eqn => e.vars) E Ns := by
  fun_prop

theorem marked_poly (b : Bool) :
    ComputableInPolyTime (fun p : Equations × Eqn => marked p.1 p.2 b) I G := by
  let r := encAffineEquation_mk_polyTime N (vars_poly.comp (snd G E)) (const (encOut := B) b)
  exact cons' r (fst G E)

theorem branchCheck_poly (b : Bool) :
    ComputableInPolyTime (fun p : Equations × Eqn => branchCheck p.1 p.2 b) I B :=
  widthCheck_poly.comp (board_poly.comp (marked_poly b))

theorem check_poly : ComputableInPolyTime check I B :=
  bool_and' (branchCheck_poly false) (branchCheck_poly true)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Readout.AffineSplit
