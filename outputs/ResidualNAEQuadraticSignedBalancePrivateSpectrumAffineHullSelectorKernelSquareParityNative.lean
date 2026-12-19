import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParity
import ResidualSemanticSupportSplitOrderNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open Direction (encVector)
open Gram (Vector)
set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev O := encOption B
private abbrev Ns := encList N
private abbrev P := encPair N N
private abbrev C := encPair Ns (encList (encList encRat))
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev E := encEqn
private abbrev G := XORSAT.encoding
private abbrev L := encPair N (encPair N B)
private abbrev Q := encPair G P
private abbrev H := encPair Ns G

theorem mask_poly : ComputableInPolyTime mask N Ns := by
  let p := CanonicalResidual.SemanticSupport.SplitOrder.unpair_poly
  let q := p.comp p.snd'
  exact ((beq p.fst' (const 0)).ite (const (encOut:=Ns) []) (cons' q.fst' (cons' q.snd' (const [])))).of_enc_eq
    (fun x=>by simp [mask])

attribute [local irreducible] mask binding in
theorem pair_equation_poly : ComputableInPolyTime (fun p : Context×Nat=>pairEquation p.1 p.2) (encPair C N) E := by
  let ctx := fst C N
  let key := snd C N
  let rep := binding_poly
  let other := listGetDWithInput ctx.fst' rep.fst' (0 : Nat)
  let both := listAppend' (mask_poly.comp key) (mask_poly.comp other)
  exact encAffineEquation_mk_polyTime N both rep.snd'

attribute [local irreducible] pairEquation in
theorem pair_rows_poly : ComputableInPolyTime pairRows C G :=
  mapWithInput (f:=fun (ctx : Context) key=>pairEquation ctx key) (fst Ns (encList (encList encRat))) pair_equation_poly

attribute [local irreducible] PrimitiveModFour.weightSum TallyAffine.equation in
theorem row_equation_poly : ComputableInPolyTime rowEquation V E := by
  let mass := PrimitiveModFour.weight_sum_poly
  let even := beq (intBin_mod' mass (const 2)) (const 0)
  let bit := beq (intBin_mod' mass (const 4)) (const 2)
  let eq := TallyAffine.equation_poly.comp (id'.prod bit)
  exact (even.ite eq (const (encOut:=E) ⟨[],true⟩)).of_enc_eq (fun v=>by simp [rowEquation])

theorem row_rows_poly : ComputableInPolyTime rowRows Vs G := map row_equation_poly

theorem board_poly : ComputableInPolyTime (fun p : System×Context=>board p.1 p.2) (encPair Vs C) G :=
  listAppend' (row_rows_poly.comp (fst Vs C)) (pair_rows_poly.comp (snd Vs C))

theorem pin_poly : ComputableInPolyTime (fun p : (Nat×Nat)×Bool=>pin p.1.1 p.1.2 p.2) (encPair P B) E :=
  encAffineEquation_mk_polyTime N
    (cons' (fst P B).fst' (cons' (fst P B).snd' (const (encOut:=Ns) []))) (snd P B)

attribute [local irreducible] pin XORSAT.solve in
theorem forced_poly : ComputableInPolyTime (fun p : Equations×(Nat×Nat)=>forced p.1 p.2.1 p.2.2) Q O := by
  let g := fst G P
  let p := snd G P
  let left := XORSAT.computableInPolyTime_solve.comp (cons' (pin_poly.comp (p.prod (const false))) g)
  let right := XORSAT.computableInPolyTime_solve.comp (cons' (pin_poly.comp (p.prod (const true))) g)
  exact left.ite (right.ite (const (encOut:=O) none) (const (some false))) (const (some true))

attribute [local irreducible] forced Feedback.candidates in
theorem choose_poly : ComputableInPolyTime (fun p : List Nat×Equations=>choose p.1 p.2) H (encOption L) := by
  let ctx := fst H P
  let p := snd H P
  let report := forced_poly.comp (ctx.snd'.prod p)
  let test := bool_and' (bool_not.comp (beq p.fst' p.snd')) (optionIsSome report)
  let found := findWithInput (test:=fun (c : List Nat×Equations) (p : Nat×Nat)=>p.1 != p.2 && (forced c.2 p.1 p.2).isSome)
    (Feedback.candidates_poly.comp (fst Ns G)) test
  let key := (fst (encPair H P) B).snd'
  let bit := snd (encPair H P) B
  let result := optionMapWithInput (f:=fun (c : (List Nat×Equations)×(Nat×Nat)) flip=>(c.2.1,c.2.2,flip))
    report (key.fst'.prod (key.snd'.prod bit))
  apply (optionElimWithInput (body:=fun (c : List Nat×Equations) p=>(forced c.2 p.1 p.2).map fun flip=>(p.1,p.2,flip))
    found (const (encOut:=encOption L) none) result).of_enc_eq
  intro c
  cases h : (Feedback.candidates c.1).find? (fun p=>p.1 != p.2 && (forced c.2 p.1 p.2).isSome) <;> simp [choose,h]

#print axioms mask_poly
#print axioms pair_equation_poly
#print axioms pair_rows_poly
#print axioms row_equation_poly
#print axioms board_poly
#print axioms forced_poly
#print axioms choose_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity

