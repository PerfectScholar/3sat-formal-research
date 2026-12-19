import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParitySaturationNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParitySaturationClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation (compacted_length_le)
open Direction (encVector)
open Gram (Vector Weight)
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev C := encPair Ns (encList (encList encRat))
private abbrev R := encOption G
private abbrev X := encPair Vs G

theorem normalize_poly : ComputableInPolyTime (fun p : List Nat×Equations=>normalize p.1 p.2) (encPair Ns G) G :=
  mapWithInput (f:=fun (p : List Nat×Equations) e=>PhaseJoin.AffineRows.canonical p.1 e)
    (snd Ns G) (PhaseJoin.AffineRows.canonical_poly.comp ((fst (encPair Ns G) E).fst'.prod (snd (encPair Ns G) E)))

theorem extend_poly : ComputableInPolyTime (fun p : Equations×Equations=>extend p.1 p.2) (encPair G G) G :=
  listAppend' CanonicalResidual.AffineRelativeBasis.select_poly (fst G G)

attribute [local irreducible] normalize extend in
theorem initial_poly : ComputableInPolyTime initial Vs G :=
  extend_poly.comp ((const (encOut:=G) []).prod (normalize_poly.comp (names_poly.prod row_rows_poly)))

attribute [local irreducible] normalize Kernel.prepare quotient pairRows in
theorem learned_poly : ComputableInPolyTime (fun p : System×Equations=>learned p.1 p.2) X G :=
  normalize_poly.comp ((names_poly.comp (fst Vs G)).prod (pair_rows_poly.comp (Kernel.prepare_poly.comp quotient_poly)))

attribute [local irreducible] normalize Kernel.prepare quotient pairRows learned extend XORSAT.solve bad in
theorem step_poly : ComputableInPolyTime (fun p : System×Equations=>step p.1 p.2) X R := by
  let ok := XORSAT.computableInPolyTime_solve.comp (snd Vs G)
  let ctx := Kernel.prepare_poly.comp quotient_poly
  let reject := bad_poly.comp (ctx.snd'.prod ((length_list N).comp ctx.fst'))
  let more := extend_poly.comp ((snd Vs G).prod learned_poly)
  exact ok.ite (reject.ite (const (encOut:=R) none) ((optionSome G).comp more)) (const none)

attribute [local irreducible] step in
theorem tick_poly : ComputableInPolyTime (fun p : System×Option Equations=>tick p.1 p.2) (encPair Vs R) R := by
  let ctx := fst (encPair Vs R) G
  let g := snd (encPair Vs R) G
  apply (optionElimWithInput (body:=fun (p : System×Option Equations) g=>step p.1 g)
    (snd Vs R) (const (encOut:=R) none) (step_poly.comp (ctx.fst'.prod g))).of_enc_eq
  intro p
  cases p.2 <;> rfl

def rowCap (n : Nat) : Nat := 2*(n*(2*n+1))+2

def storage (n : Nat) : Nat := (n+1)*(2*rowCap n+1)+1

theorem board_size (vs : System) (g : Equations) (inv : Invariant vs g) :
    (G g).length+1 ≤ storage (Ns (names vs)).length := by
  let ns := names vs
  let n := (Ns ns).length
  have nsCount : ns.length≤n := length_le_length_encList N ns
  have rowBound (e : Eqn) (em : e∈g) : (E e).length≤rowCap n := by
    have fits := inv.2.1 e em
    have count : e.vars.length≤ns.length := List.Nodup.length_le_of_subset fits.1 fits.2
    have each (x : Nat) (xm : x∈e.vars) : (N x).length≤n :=
      length_le_encList_of_mem N (fits.2 xm)
    have code := (length_encList_le N e.vars each).trans (Nat.mul_le_mul_right _ (count.trans nsCount))
    change (encAffineEquation N e).length≤_
    rw [encAffineEquation_apply,length_encPair,encBool_apply,List.length_singleton]
    dsimp only
    unfold rowCap
    omega
  have count : g.length≤n+1 := (compacted_length_le inv.2.1 inv.2.2).trans (Nat.add_le_add_right nsCount 1)
  have code := (length_encList_le E g rowBound).trans (Nat.mul_le_mul_right _ count)
  exact Nat.add_le_add_right code 1

theorem reachable_size (vs : System) (n : Nat) :
    (R ((tick vs)^[n] (some (initial vs)))).length ≤ storage (Ns (names vs)).length := by
  have valid := iterate_valid vs (some (initial vs)) n (initial_invariant vs)
  cases h : (tick vs)^[n] (some (initial vs)) with
  | none => simp [encOption_none,storage]
  | some g =>
    rw [encOption_some,List.length_cons]
    rw [h] at valid
    exact board_size vs g valid

private theorem storage_poly : PolyBounded (fun vs : System=>(Vs vs).length)
    (fun vs=>storage (Ns (names vs)).length) := by
  unfold storage rowCap
  have n := names_poly.polyBounded_length
  let r := ((PolyBounded.const 2).mul (n.mul (((PolyBounded.const 2).mul n).add (.const 1)))).add (.const 2)
  exact (((n.add (.const 1)).mul (((PolyBounded.const 2).mul r).add (.const 1))).add (.const 1))

attribute [local irreducible] initial tick names in
theorem close_poly : ComputableInPolyTime close Vs R :=
  ComputableInPolyTime.iterateWith (step:=fun vs state=>tick vs state) (id' (encIn:=Vs))
    (unary_add' ((length_list N).comp names_poly) (const 2)) ((optionSome G).comp initial_poly)
    tick_poly storage_poly (fun vs n _=>reachable_size vs n)

#print axioms normalize_poly
#print axioms extend_poly
#print axioms step_poly
#print axioms tick_poly
#print axioms board_size
#print axioms close_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Saturation




