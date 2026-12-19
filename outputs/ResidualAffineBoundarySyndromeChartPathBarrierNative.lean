import ResidualAffineBoundarySyndromeChartPathBarrierRealize
import ResidualAffineBoundarySyndromeChartPathBarrierAffine
import ResidualAffineBoundarySyndromeChartFusionNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.PathBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath.TwoCut.ScopedFlips (tabulate)

set_option maxHeartbeats 1450000

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev H := encPair (encPair B B) (encPair B B)
private abbrev T := encPair H H
private abbrev Sc := encPair N (encPair N N)
private abbrev V := encPair Sc T
private abbrev Q := encPair U U

private theorem range_poly : ComputableInPolyTime List.range U (encList U) :=
  (unary_range' (id' (encIn := U))).of_enc_eq (fun _ => by simp)

private theorem origins_poly : ComputableInPolyTime origins U (encList U) := by
  let current := snd U U
  let terminal := fst U U
  let next := unary_add' current (const 1)
  let nonzero := unary_lt' (const 0) current
  have test : ComputableInPolyTime
      (fun p : Nat × Nat => Decidable.decide (0 < p.2 ∧ p.2+1 < p.1)) Q B :=
    (bool_and' nonzero (unary_lt' next terminal)).of_enc_eq (fun _ => by simp)
  exact filterWithInput (test := fun m j => Decidable.decide (0 < j ∧ j+1 < m)) range_poly test

theorem table_poly :
    ComputableInPolyTime (fun p : Nat × Nat => table p.1 p.2) Q V := by
  let j := snd U U
  let m := fst U U
  let x := const (encIn := Q) (encOut := N) 0
  let y := unary_to_binary.comp j
  let z := unary_to_binary.comp (unary_add' j (const 1))
  let names := x.prod (y.prod z)
  let flag := decide_eq' j (const 1)
  let endAt := decide_eq' (unary_add' j (const 2)) m
  have truth : ComputableInPolyTime (fun p : Bool × Bool => tabulate fun w =>
      !w.1 && ((w.2.1 && !w.2.2) || (p.1 && !w.2.1) || (p.2 && w.2.2))) (encPair B B) T := of_finite _
  exact (names.prod (truth.comp (flag.prod endAt))).of_enc_eq (fun p => by
    simp only [table,Function.comp_apply]
    have one : (Decidable.decide (p.2 = 1)) = (p.2 == 1) :=
      Bool.eq_iff_iff.mpr (by simp)
    have two : (Decidable.decide (p.2 + 2 = p.1)) = (p.2 + 2 == p.1) :=
      Bool.eq_iff_iff.mpr (by simp)
    rw [one,two])

theorem tables_poly : ComputableInPolyTime tables U (encList V) :=
  mapWithInput (f := table) origins_poly table_poly

theorem sourceRow_poly :
    ComputableInPolyTime (fun p : Nat × Nat => sourceRow p.1 p.2) Q R := by
  let i := snd U U
  let m := fst U U
  let right := unary_add' i (const 1)
  let gate := const (0,true) (encIn := Q) (encOut := L)
  let left := (unary_to_binary.comp i).prod (const (encOut := B) false)
  let next := (unary_to_binary.comp right).prod (const (encOut := B) true)
  let first := cons' gate (const (encOut := R) [(1,true)])
  let last := cons' gate (cons' left (const (encOut := R) []))
  let middle := cons' gate (cons' left (cons' next (const (encOut := R) [])))
  exact ((decide_eq' i (const 0)).ite first ((decide_eq' right m).ite last middle)).of_enc_eq
    (fun _ => by simp only [sourceRow,Function.comp_apply,decide_eq_true_eq])

theorem sourceCNF_poly : ComputableInPolyTime sourceCNF U encCNF :=
  mapWithInput (f := sourceRow) range_poly sourceRow_poly

theorem construction_poly : ComputableInPolyTime (fun m => (sourceCNF m,tables m))
    encUnary (encPair encCNF (encList V)) := sourceCNF_poly.prod tables_poly

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.PathBarrier
