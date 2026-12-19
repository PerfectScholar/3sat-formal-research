import ResidualHornSharedProductFactoredTransversalTriangleCoverage
import ResidualHornSharedProductFactoredTransversalTriangleForestComponentPinNative
import ResidualBinaryTorsoPathActual

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Coverage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineClauseVolume (Query weight weight_poly compatibleDenials compatible_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 1500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev G := encSystem
private abbrev E := encPair R N
private abbrev J := encPair E U
private abbrev W := encList E
private abbrev P := encPair G C
private abbrev O := encOption C
private abbrev Task := Equations × (Nat × Pool)
private abbrev T := encPair G (encPair N W)
private abbrev A := encPair T J

theorem portfolio_poly : ComputableInPolyTime portfolio P W := by
  let eligible := (filter (unary_le' (length_list L) (const (encOut := U) 3))).comp (snd G C)
  let r := snd P R
  let mark := r.prod ((weight_poly 3).comp ((fst P R).fst'.prod r))
  let marked := mapWithInput (f := fun (q : Query) c => (c,weight 3 q.1 c)) eligible mark
  exact (filter (bool_not.comp (beq (snd R N) (const 0)))).comp marked

theorem retained_poly :
    ComputableInPolyTime (fun p : (Equations × Clause Nat) × Pool => retained p.1.1 p.1.2 p.2)
      (encPair (encPair G R) W) W := by
  let query := encPair (encPair G R) W
  let fields := (fst query E).fst'
  let pair := fields.snd'.prod (snd query E).fst'
  exact filterWithInput (test := fun (p : (Equations × Clause Nat) × Pool) e =>
    !compatibleDenials (p.1.1,(p.1.2,e.1))) (snd (encPair G R) W)
    (bool_not.comp (compatible_poly.comp (fields.fst'.prod pair)))

attribute [local irreducible] search retained in
theorem search_poly (k : Nat) :
    ComputableInPolyTime (fun p : Task => search p.1 k p.2.1 p.2.2) T O := by
  let todo := snd G (encPair N W)
  let done := beq todo.fst' (const (encOut := N) 0)
  induction k with
  | zero =>
    exact (done.ite (const (some [] : Option (CNF Nat))) (const none)).of_enc_eq
      (fun _ => by rw [search])
  | succ k ih =>
    let ctx := fst T J
    let e := snd T J
    let mark := e.fst'
    let need := ctx.snd'.fst'
    let pool := ctx.snd'.snd'
    let left := binary_sub' need mark.snd'
    let suffix := listDropWithInput pool (unary_succ.comp e.snd')
    have aligned : ComputableInPolyTime
        (fun p : Task × (Cell × Nat) => after p.1.1 p.1.2.2 p.2) A W :=
      retained_poly.comp ((ctx.fst'.prod mark.fst').prod suffix)
    let sub := ih.comp (ctx.fst'.prod (left.prod aligned))
    have prepend : ComputableInPolyTime
        (fun p : (Task × (Cell × Nat)) × CNF Nat => p.1.2.1.1::p.2) (encPair A C) C :=
      cons' (fst A C).snd'.fst'.fst' (snd A C)
    let keep := optionMapWithInput (f := fun (p : Task × (Cell × Nat)) tail => p.2.1.1::tail) sub prepend
    let offer (p : Task) (r : Cell × Nat) :=
      if r.1.2 ≤ p.2.1 then (search p.1 k (p.2.1-r.1.2) (after p.1 p.2.2 r)).map (r.1.1::·)
      else none
    have offerTime : ComputableInPolyTime (fun p : Task × (Cell × Nat) => offer p.1 p.2) A O :=
      ((binary_le' mark.snd' need).ite keep (const none)).of_enc_eq (fun p => by
        by_cases h : p.2.1.2 ≤ p.1.2.1 <;> simp [offer,h])
    have scan : ComputableInPolyTime (fun p : Task => p.2.2.zipIdx.findSome? (offer p)) T O :=
      findSome_poly (offer := offer) ((zipIdx E).comp todo.snd') offerTime
    exact (done.ite (const (some [] : Option (CNF Nat))) scan).of_enc_eq
      (fun _ => by rw [search])

attribute [local irreducible] search portfolio in
theorem cover_poly : ComputableInPolyTime cover P O :=
  ((search_poly 8).comp ((fst G C).prod ((const (encOut := N) 8).prod portfolio_poly))).of_enc_eq
    (fun _ => by rw [cover]; rfl)

theorem refute_poly : ComputableInPolyTime refute P (encOption B) :=
  optionMapWithInput (f := fun (_ : Query) (_ : CNF Nat) => false) cover_poly (const false)

attribute [local irreducible] cover refute Projection.Forest.Schedule.Components.Pin.solve in
theorem solve_cnf_poly : ComputableInPolyTime solveCNF C (encOption B) :=
  (BinaryTorsoPath.Mixed.orElse_poly
    (refute_poly.comp ((const (encOut := G) []).prod id'))
    Projection.Forest.Schedule.Components.Pin.solve_poly).of_enc_eq
      (fun _ => by rw [solveCNF]; rfl)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Coverage
