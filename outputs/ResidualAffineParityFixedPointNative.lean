import ResidualAffineParityFixedPointRank
import PvsNPNativeBridge

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Feedback.FixedPoint

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open PhaseJoin.AffineRows (Eqn Equations encEqn)
open PhaseJoin.AffineClauseVolume (Satisfiable)

private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev E := encEqn
private abbrev N := encNat
private abbrev U := encUnary
private abbrev V := encList N
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev A := encPair C U

set_option maxHeartbeats 1500000

private theorem coordinate_poly (j : Nat) (d : Bool) (offset : Nat) :
    ComputableInPolyTime (fun c => 3 * pack c j d + offset) U N := by
  have packed : ComputableInPolyTime (fun c => pack c j d) U N :=
    binary_add' (binary_add' (binary_mul' (const 8) unary_to_binary) (const (2*j))) (const d.toNat)
  exact binary_add' (binary_mul' (const 3) packed) (const offset)

private theorem literal_at_poly (j : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => literalAt p.1 p.2 j) A L := by
  have row : ComputableInPolyTime (fun p : CNF Nat × Nat => p.1.getD p.2 []) A R :=
    listGetDWithInput (fst C U) (snd C U) []
  exact listGetDWithInput row (const (encOut := U) j) (0,false)

private theorem ordinary_row_poly (j : Nat) (d : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => ordinaryRow p.1 p.2 j d) A R := by
  let s := (coordinate_poly j d 1).comp (snd C U)
  let v := (coordinate_poly j d 2).comp (snd C U)
  let sign := (snd N B).comp (literal_at_poly j)
  exact (cons' (s.prod (const false)) (cons' (v.prod sign) (const []))).of_enc_eq (fun _ => rfl)

private theorem ordinary_step_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat =>
      (List.range 3).flatMap fun j => [ordinaryRow p.1 p.2 j false,ordinaryRow p.1 p.2 j true]) A C := by
  exact flatMapConst (List.range 3) (fun j _ =>
    cons' (ordinary_row_poly j false) (cons' (ordinary_row_poly j true) (const [])))

private theorem row_indices_poly :
    ComputableInPolyTime (fun f : CNF Nat => List.range f.length) C (encList U) :=
  ComputableInPolyTime.range.comp (length_list R)

theorem ordinary_poly : ComputableInPolyTime ordinary C C :=
  flatMapWithInput (f := fun f c =>
    (List.range 3).flatMap fun j => [ordinaryRow f c j false,ordinaryRow f c j true])
    row_indices_poly ordinary_step_poly

private theorem parity_row_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => parityRow p.2) A E := by
  let s (j : Nat) := (coordinate_poly j false 1).comp (snd C U)
  exact (encAffineEquation_mk_polyTime N (cons' (s 0) (cons' (s 1) (cons' (s 2) (const []))))
    (const true)).of_enc_eq (fun _ => rfl)

private theorem links_poly (j : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => links p.1 p.2 j) A G := by
  let s (d : Bool) := (coordinate_poly j d 1).comp (snd C U)
  let v (d : Bool) := (coordinate_poly j d 2).comp (snd C U)
  let name := binary_mul' (const 3) ((fst N B).comp (literal_at_poly j))
  let eqn {left right : (CNF Nat × Nat) → Nat}
      (l : ComputableInPolyTime left A N) (r : ComputableInPolyTime right A N) :=
    encAffineEquation_mk_polyTime N (cons' l (cons' r (const []))) (const false)
  exact (cons' (eqn (s false) (s true)) (cons' (eqn (v false) name)
    (cons' (eqn (v true) name) (const [])))).of_enc_eq (fun _ => rfl)

private theorem board_step_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => parityRow p.2 :: (List.range 3).flatMap (links p.1 p.2))
      A G :=
  cons' parity_row_poly (flatMapConst (List.range 3) (fun j _ => links_poly j))

theorem board_poly : ComputableInPolyTime board C G :=
  flatMapWithInput (f := fun f c => parityRow c :: (List.range 3).flatMap (links f c))
    row_indices_poly board_step_poly

theorem source_poly : ComputableInPolyTime source C C :=
  cons' (const (encOut := R) [(0,true),(0,false),(0,true)]) SupportBlindReduction.reduceThreeSAT_poly

theorem reduce_poly : ComputableInPolyTime reduce C M :=
  (board_poly.prod ordinary_poly).comp source_poly

def FixedSAT : Set State := {s | RankTwoFixed s ∧ Satisfiable s}

theorem fixed_reduction : PolyTimeReducible C M ThreeSAT FixedSAT := by
  refine ⟨reduce,reduce_poly,fun f => ?_⟩
  exact ⟨fun yes => ⟨reduce_fixed f,(reduce_exact f).mpr yes⟩,fun found => (reduce_exact f).mp found.2⟩

theorem fixed_npHard : NPHard M FixedSAT :=
  ThreeSAT_npHard.trans fixed_reduction

theorem P_eq_NP_of_rank_two_fixed_decider (solve : State → Bool)
    (certified : ComputableInPolyTime solve M B)
    (correct : ∀ s, RankTwoFixed s → (solve s = true ↔ Satisfiable s))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solve ∘ reduce) (certified.comp reduce_poly)
    (fun f => (correct _ (reduce_fixed f)).trans (reduce_exact f)) enc

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Feedback.FixedPoint
