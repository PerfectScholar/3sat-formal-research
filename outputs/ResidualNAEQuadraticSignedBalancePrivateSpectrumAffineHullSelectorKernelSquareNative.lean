import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector)
open Direction (encVector)
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev O := encOption B
private abbrev W := encPair N I
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev R := encOption Vs
private abbrev Ns := encList N
private abbrev C := encPair Ns (encList (encList encRat))
private abbrev P := encPair N N
private abbrev Q := encPair N V

theorem pair_poly : ComputableInPolyTime (fun p : Nat×Nat=>pairKey p.1 p.2) P N := by
  let x := fst N N
  let y := snd N N
  let pair := binary_pair' (const 1) (binary_pair' (binary_min' x y) (binary_max' x y))
  exact ((beq x y).ite (const anchor) pair).of_enc_eq (fun p=>by simp [pairKey])

attribute [local irreducible] pairKey in
theorem row_poly : ComputableInPolyTime (fun p : Nat×Vector=>row p.1 p.2) Q V := by
  let w := snd Q W
  let j := (fst Q W).fst'
  have cell : ComputableInPolyTime (fun p : (Nat×Vector)×(Nat×Int)=>(pairKey p.2.1 p.1.1,p.2.2))
      (encPair Q W) W := (pair_poly.comp (w.fst'.prod j)).prod w.snd'
  exact mapWithInput (f:=fun (p : Nat×Vector) (w : Nat×Int)=>(pairKey w.1 p.1,w.2))
    (snd N V) cell

attribute [local irreducible] row names in
theorem lift_poly : ComputableInPolyTime liftSystem Vs Vs := by
  let ctx := fst (encPair Vs N) V
  let v := snd (encPair Vs N) V
  let rowCode := row_poly.comp (ctx.snd'.prod v)
  let rows := mapWithInput (f:=fun (p : System×Nat) v=>row p.2 v) (fst Vs N) rowCode
  exact flatMapWithInput (encB:=V) (f:=fun (vs : System) j=>vs.map (row j)) names_poly rows

attribute [local irreducible] Kernel.prepare bad compressedCached in
theorem reduce_poly : ComputableInPolyTime linearReduce Vs R := by
  let stage := Kernel.prepare_poly.prod (id' (encIn:=Vs))
  let ctx := fst C Vs
  let count := (length_list N).comp ctx.fst'
  let reject := bad_poly.comp (ctx.snd'.prod count)
  let accept := (optionSome Vs).comp compressed_cached_poly
  exact (reject.ite (const (encOut:=R) none) accept).comp stage

attribute [local irreducible] linearReduce Kernel.emptySystem in
theorem close_poly (next : System→Option Bool) (native : ComputableInPolyTime next Vs O) :
    ComputableInPolyTime (closeWith next) Vs O := by
  let rows := snd Vs Vs
  let branch := (Kernel.empty_system_poly.comp rows).ite (const (some true)) (native.comp rows)
  apply (optionElimWithInput (body:=fun (_ : System) reduced=>
    if Kernel.emptySystem reduced then some true else next reduced) reduce_poly
    (const (encOut:=O) (some false)) branch).of_enc_eq
  intro vs
  cases h : linearReduce vs <;> simp [closeWith,h]

attribute [local irreducible] closeWith liftSystem in
theorem search_poly (d : Nat) : ComputableInPolyTime (search d) Vs O := by
  induction d with
  | zero => exact close_poly _ (const none)
  | succ d ih => exact close_poly _ (ih.comp lift_poly)

theorem iterate_poly (d : Nat) : ComputableInPolyTime (liftSystem^[d]) Vs Vs := by
  induction d with
  | zero => exact id'
  | succ d ih =>
    apply (lift_poly.comp ih).of_enc_eq
    intro vs
    rw [Function.comp_apply,Function.iterate_succ_apply']

#print axioms pair_poly
#print axioms row_poly
#print axioms lift_poly
#print axioms reduce_poly
#print axioms search_poly
#print axioms iterate_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square

