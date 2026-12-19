import ResidualAffineDenialOrbitSparseHull
import ResidualAffineDenialOrbitTwoKernelsNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.SparseHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem encEqn)

set_option maxHeartbeats 3700000
set_option maxRecDepth 22500
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev W := encBits
private abbrev T := encPair G (encList W)
private abbrev Ts := encList T
private abbrev P := encPair T T
private abbrev I := encPair G P
private abbrev J := encPair G Ts
private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool

theorem charge_poly : ComputableInPolyTime (fun p : (Nat × AffineRows.Equations) × Table =>
    charge p.1.1 p.1.2 p.2) (encPair (encPair U G) T) N := by
  let env := fst (encPair U G) T
  let t := snd (encPair U G) T
  let size := unary_to_binary.comp ((length_list W).comp t.snd')
  let weight := TwoKernels.weight_poly.comp (env.fst'.prod (env.snd'.prod t.fst'))
  exact binary_mul' size weight

theorem total_poly : ComputableInPolyTime (fun p : Nat × Input => total p.1 p.2)
    (encPair U J) N := by
  let env := fst (encPair U J) T
  let t := snd (encPair U J) T
  let item := charge_poly.comp ((env.fst'.prod env.snd'.fst').prod t)
  let charges := mapWithInput (f := fun (p : Nat × Input) t => charge p.1 p.2.1 t)
    (snd U J).snd' item
  exact binary_sum.comp charges

theorem light_poly : ComputableInPolyTime (fun p : Nat × Input => light p.1 p.2)
    (encPair U J) B :=
  binary_lt' (binary_mul' (const 2) total_poly) (binary_two_pow.comp (fst U J))

theorem pairLight_poly : ComputableInPolyTime (fun p : PairHull.Input => light (pairCap p) (pairData p)) I B := by
  let p := id' (encIn := I)
  let left := p.snd'.fst'
  let right := p.snd'.snd'
  let cap := unary_add' ((length_list encEqn).comp left.fst') ((length_list encEqn).comp right.fst')
  let family := cons' left (cons' right (const []))
  exact light_poly.comp (cap.prod (p.fst'.prod family))

theorem decidePair_poly (prior : ComputableInPolyTime PairHull.decidePair I B) :
    ComputableInPolyTime decidePair I B :=
  pairLight_poly.ite (XORSAT.computableInPolyTime_solve.comp (fst G P)) prior

#print axioms light_poly
#print axioms pairLight_poly
#print axioms decidePair_poly

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.SparseHull
