import ResidualAffineCoverMultiplicity
import ResidualAffineCoverLeafNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace CanonicalResidual.PhaseJoin.AffineCoverMultiplicity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encEqn)
open AffineCoverLeaf (Query Denials)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 1300000
set_option maxRecDepth 13000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev O := encOption B
private abbrev N := encNat
private abbrev U := encUnary
private abbrev G := XORSAT.encoding
private abbrev D := encList G
private abbrev Q := encPair G D
private abbrev T := encPair G D
private abbrev Pair := encPair G G
private abbrev Input := encPair N (encPair N (encPair N N))

theorem tails_poly : ComputableInPolyTime (tails (α := Equations)) D (encList T) := by
  let I := encPair G U
  let f := fst D I
  let i := snd D I
  let drop := listDropWithInput f (unary_add' i.snd' (const 1))
  exact mapWithInput (f := fun (ds : Denials) (t : Equations × Nat) => (t.1,ds.drop (t.2+1)))
    (zipIdx G) (i.fst'.prod drop)

theorem pairs_poly : ComputableInPolyTime (pairs (α := Equations)) D (encList Pair) := by
  have fromTail : ComputableInPolyTime (fun p : Equations × Denials => p.2.map (p.1,·)) T (encList Pair) :=
    mapWithInput (f := fun (p : Equations × Denials) e => (p.1,e)) (snd G D) ((fst T G).fst'.prod (snd T G))
  exact flatMapWithInput (f := fun (_ : Denials) (p : Equations × Denials) => p.2.map (p.1,·))
    tails_poly (fromTail.comp (snd D T))

theorem precision_poly : ComputableInPolyTime precision Q U :=
  unary_mul' (const 2) ((length_list encEqn).comp ((flatten encEqn).comp (snd G D)))

theorem scale_poly : ComputableInPolyTime scale Q N := binary_two_pow.comp precision_poly

theorem single_poly : ComputableInPolyTime single Q N := by
  let p := fst Q G
  let job := (precision_poly.comp p).prod (p.fst'.prod (snd Q G))
  let terms := mapWithInput (f := fun (q : Query) d => SmallCoverage.mass (precision q) (q.1,d))
    (snd G D) (AffineCoverLeaf.mass_poly.comp job)
  exact binary_sum.comp terms

theorem double_poly : ComputableInPolyTime double Q N := by
  let p := fst Q Pair
  let ds := snd Q Pair
  let job := (precision_poly.comp p).prod (p.fst'.prod (listAppend' ds.fst' ds.snd'))
  let terms := mapWithInput (f := fun (q : Query) (de : Equations × Equations) =>
      SmallCoverage.mass (precision q) (q.1,de.1 ++ de.2))
    (pairs_poly.comp (snd G D)) (AffineCoverLeaf.mass_poly.comp job)
  exact binary_sum.comp terms

theorem judge_poly : ComputableInPolyTime judge Input O := by
  let input := (id' (encIn := Input))
  let m := input.fst'
  let unit := input.snd'.fst'
  let a := input.snd'.snd'.fst'
  let b := input.snd'.snd'.snd'
  let twice := binary_mul' (const 2) b
  let high := binary_lt' (binary_mul' m a) (binary_add' twice (binary_mul' m unit))
  let k := binary_div' a unit
  let positive := binary_lt' (const 0) k
  let square := binary_mul' (binary_mul' k (binary_add' k (const 1))) unit
  let equal := beq (binary_add' twice square) (binary_mul' (binary_mul' (const 2) k) a)
  exact (high.ite (const (encOut := O) (some true))
    ((bool_and' positive equal).ite (const (some false)) (const none))).of_enc_eq
    (fun p => by simp only [judge,decide_eq_true_eq])

attribute [local irreducible] judge single double scale in
theorem run_poly : ComputableInPolyTime run Q O := by
  unfold run
  let live := XORSAT.computableInPolyTime_solve.comp (fst G D)
  let empty := (listIsEmpty' G).comp (snd G D)
  let m := unary_to_binary.comp ((length_list G).comp (snd G D))
  let job := m.prod (scale_poly.prod (single_poly.prod double_poly))
  exact live.ite (empty.ite (const (some true)) (judge_poly.comp job)) (const (some false))

#print axioms tails_poly
#print axioms pairs_poly
#print axioms precision_poly
#print axioms scale_poly
#print axioms single_poly
#print axioms double_poly
#print axioms judge_poly
#print axioms run_poly

end CanonicalResidual.PhaseJoin.AffineCoverMultiplicity
