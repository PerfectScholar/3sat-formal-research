import ResidualAffineDenialOrbitPairHullSweep
import ResidualAffineOracleHullNative
import ResidualAffineDenialOrbitAffineComplementPartialNative
import ResidualAffineDenialOrbitSparseHullNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (Pins pins pins_poly)

set_option maxHeartbeats 4900000
set_option maxRecDepth 22000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev W := encBits
private abbrev T := encPair G (encList W)
private abbrev Ts := encList T
private abbrev P := encPair T T
private abbrev I := encPair G P
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev K := encList encNat
private abbrev F := encPair (encPair G G) W
private abbrev J := encPair F Ts

theorem rebase_poly : ComputableInPolyTime rebase (encPair G T) T :=
  CollectiveCover.table_poly.comp (CollectiveCover.localQuery_poly.comp
    ((Feedback.bare_poly.comp (fst G T)).prod (snd G T)))

theorem decidePair_poly : ComputableInPolyTime decidePair I B := by
  let base := fst G P
  let charts := snd G P
  let left := rebase_poly.comp (base.prod charts.fst')
  let right := rebase_poly.comp (base.prod charts.snd')
  exact bool_and' (XORSAT.computableInPolyTime_solve.comp base)
    (TwoKernels.compare_poly.comp (base.prod (left.prod right)))

private theorem restricted_poly {decide : Input → Bool} (solver : ComputableInPolyTime decide I B) :
    ComputableInPolyTime (fun p : (Input × AffineRows.Equations) × Pins =>
      decide (p.1.2 ++ (pins p.2 ++ p.1.1.1),p.1.1.2)) (encPair (encPair I G) R) B := by
  let env := fst (encPair I G) R
  let pinRows := pins_poly.comp (snd (encPair I G) R)
  let allRows := listAppend' env.snd' (listAppend' pinRows env.fst'.fst')
  exact solver.comp (allRows.prod env.fst'.snd')

theorem ask_poly : ComputableInPolyTime (fun p : (Input × AffineRows.Equations) × Pins => ask p.1.1 p.1.2 p.2)
    (encPair (encPair I G) R) B := restricted_poly decidePair_poly

theorem hull_poly : ComputableInPolyTime hull (encPair I K) G :=
  AffineOracleHull.hull_poly I (ask := ask) ask_poly

theorem sparseHull_poly : ComputableInPolyTime SparseHull.hull (encPair I K) G :=
  AffineOracleHull.hull_poly I (ask := SparseHull.ask) (restricted_poly (SparseHull.decidePair_poly decidePair_poly))

private theorem pairRequest_poly :
    ComputableInPolyTime (fun p : (Feedback.Input × Table) × Table => pairRequest p.1.1 p.1.2 p.2)
      (encPair (encPair J T) T) (encPair I K) := by
  let l := fst (encPair J T) T
  let r := snd (encPair J T) T
  let base := CollectiveCover.conditioned_poly.comp l.fst'.fst'
  let names := Feedback.names_poly.comp l.fst'
  exact (base.prod (l.snd'.prod r)).prod names

theorem learned_poly : ComputableInPolyTime learned J G := by
  let inner := flatMapWithInput (f := fun (p : Feedback.Input × Table) right => SparseHull.hull (pairRequest p.1 p.2 right))
    (fst J T).snd' (sparseHull_poly.comp pairRequest_poly)
  exact flatMapWithInput (f := fun (p : Feedback.Input) left => p.2.flatMap fun right => SparseHull.hull (pairRequest p left right))
    (snd F Ts) inner

theorem enriched_poly : ComputableInPolyTime enriched J J := by
  let base := CollectiveCover.conditioned_poly.comp (fst F Ts)
  exact (Feedback.bare_poly.comp (listAppend' base learned_poly)).prod (snd F Ts)

theorem run_poly : ComputableInPolyTime run J (encOption B) :=
  Partial.run_poly.comp enriched_poly

theorem refutes_poly : ComputableInPolyTime refutes J B :=
  beq run_poly (const (some false))

#print axioms decidePair_poly
#print axioms hull_poly
#print axioms sparseHull_poly
#print axioms learned_poly
#print axioms run_poly

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairHull
