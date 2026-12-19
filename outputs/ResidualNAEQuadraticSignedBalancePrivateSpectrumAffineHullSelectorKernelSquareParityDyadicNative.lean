import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open Gram (Vector)
open Direction (encVector)
set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

abbrev U := encUnary
abbrev N := encNat
abbrev B := encBool
abbrev I := encIntBin
abbrev Is := encList I
abbrev Us := encList U
abbrev R := encPair Is I
abbrev Rs := encList R
abbrev G := XORSAT.encoding
abbrev E := encEqn
abbrev P := encPair U R
abbrev Q := encPair U (encPair U Rs)

enc_structure encState : State where
  precision : U,
  remaining : Us,
  data : Rs,
  learned : G

abbrev S := encState
abbrev O := encOption S

theorem modulus_poly : ComputableInPolyTime modulus U I :=
  intBin_pow.comp ((const (encOut:=I) 2).prod id')

theorem coeff_poly : ComputableInPolyTime (fun p : Row×Nat=>coeff p.1 p.2) (encPair R U) I :=
  listGetDWithInput (fst R U).fst' (snd R U) 0

theorem vector_poly : ComputableInPolyTime (fun p : Nat×Row=>vector p.1 p.2) P encVector := by
  let i := snd P U
  let row := (fst P U).snd'
  exact mapWithInput (f:=fun (p : Nat×Row) i=>(i,coeff p.2 i))
    (unary_range' (fst U R)) ((unary_to_binary.comp i).prod (coeff_poly.comp (row.prod i)))

attribute [local irreducible] vector TallyAffine.equation in
theorem equation_poly : ComputableInPolyTime (fun p : Nat×Row=>equation p.1 p.2) P E :=
  TallyAffine.equation_poly.comp (vector_poly.prod (beq (intBin_mod' (snd U R).snd' (const 2)) (const 1)))

private abbrev A := encPair U (encPair U R)

attribute [local irreducible] modulus coeff in
theorem reduce_poly : ComputableInPolyTime (fun p : Nat×Nat×Row=>reduce p.1 p.2.1 p.2.2) A R := by
  let ctx := fst A U
  let i := snd A U
  let md := modulus_poly.comp ctx.snd'.fst'
  let cell := intBin_mod' (coeff_poly.comp (ctx.snd'.snd'.prod i)) md
  let values := mapWithInput (f:=fun (p : Nat×Nat×Row) i=>coeff p.2.2 i%modulus p.2.1)
    (unary_range' (fst U (encPair U R))) cell
  exact values.prod (intBin_mod' (snd U (encPair U R)).snd'.snd' (modulus_poly.comp (snd U (encPair U R)).fst'))

private abbrev J := encPair U (encPair U (encPair R R))

attribute [local irreducible] coeff in
theorem mixed_poly : ComputableInPolyTime (fun p : Nat×Nat×Row×Row=>mixed p.1 p.2.1 p.2.2.1 p.2.2.2) J R := by
  let ctx := fst J U
  let j := snd J U
  let i := ctx.snd'.fst'
  let p := ctx.snd'.snd'.fst'
  let r := ctx.snd'.snd'.snd'
  let a := coeff_poly.comp (p.prod i)
  let b := coeff_poly.comp (r.prod i)
  let cell := intBin_sub' (intBin_mul' a (coeff_poly.comp (r.prod j))) (intBin_mul' b (coeff_poly.comp (p.prod j)))
  let values := mapWithInput (f:=fun (p : Nat×Nat×Row×Row) j=>
    coeff p.2.2.1 p.2.1*coeff p.2.2.2 j-coeff p.2.2.2 p.2.1*coeff p.2.2.1 j)
    (unary_range' (fst U (encPair U (encPair R R)))) cell
  let arg := snd U (encPair U (encPair R R))
  let p' := arg.snd'.fst'
  let r' := arg.snd'.snd'
  let a' := coeff_poly.comp (p'.prod arg.fst')
  let b' := coeff_poly.comp (r'.prod arg.fst')
  exact values.prod (intBin_sub' (intBin_mul' a' r'.snd') (intBin_mul' b' p'.snd'))

private abbrev C := encPair U (encPair U (encPair U (encPair R R)))

attribute [local irreducible] mixed reduce in
theorem clear_poly : ComputableInPolyTime (fun p : Nat×Nat×Nat×Row×Row=>clear p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) C R := by
  let n := fst U (encPair U (encPair U (encPair R R)))
  let rest := snd U (encPair U (encPair U (encPair R R)))
  let mix := mixed_poly.comp (n.prod rest.snd')
  exact reduce_poly.comp (n.prod (rest.fst'.prod mix))

attribute [local irreducible] coeff in
theorem half_poly : ComputableInPolyTime (fun p : Nat×Row=>half p.1 p.2) P R := by
  let i := snd P U
  let row := (fst P U).snd'
  let w := intBin_div' (coeff_poly.comp (row.prod i)) (const 2)
  let out := mapWithInput (f:=fun (p : Nat×Row) i=>coeff p.2 i/2) (unary_range' (fst U R)) w
  exact out.prod (intBin_div' (snd U R).snd' (const 2))

theorem state_mk_poly {α : Type} {enc : α ↪ List Bool}
    {k : α→Nat} {ns : α→List Nat} {rs : α→Rows} {g : α→Equations}
    (hk : ComputableInPolyTime k enc U) (hn : ComputableInPolyTime ns enc Us)
    (hr : ComputableInPolyTime rs enc Rs) (hg : ComputableInPolyTime g enc G) :
    ComputableInPolyTime (fun x=>State.mk (k x) (ns x) (rs x) (g x)) enc S := by fun_prop

theorem precision_poly : ComputableInPolyTime State.precision S U := by fun_prop
theorem remaining_poly : ComputableInPolyTime State.remaining S Us := by fun_prop
theorem data_poly : ComputableInPolyTime State.data S Rs := by fun_prop
theorem learned_poly : ComputableInPolyTime State.learned S G := by fun_prop

theorem candidates_poly : ComputableInPolyTime candidates S (encList P) := by
  let ctx := fst S U
  let i := snd S U
  let row := mapWithInput (f:=fun (p : State×Nat) r=>(p.2,r))
    (data_poly.comp ctx) ((fst (encPair S U) R).snd'.prod (snd (encPair S U) R))
  exact flatMapWithInput (f:=fun (s : State) i=>s.data.map fun r=>(i,r)) remaining_poly row

attribute [local irreducible] coeff candidates in
theorem choose_poly : ComputableInPolyTime choose S (encOption P) := by
  let p := snd S P
  let odd := beq (intBin_mod' (coeff_poly.comp (p.snd'.prod p.fst')) (const 2)) (const 1)
  exact findWithInput (test:=fun (_ : State) (p : Nat×Row)=>coeff p.2 p.1%2==1) candidates_poly odd

private abbrev T := encPair U S
private abbrev H := encPair T P

attribute [local irreducible] clear equation in
theorem pivot_poly : ComputableInPolyTime (fun p : (Nat×State)×(Nat×Row)=>pivotStep p.1.1 p.1.2 p.2) H S := by
  let arg := fst T P
  let s := arg.snd'
  let p := snd T P
  let k := precision_poly.comp s
  let ns := remaining_poly.comp s
  let filtered := filterWithInput (test:=fun (p : (Nat×State)×(Nat×Row)) j=>j != p.2.1) ns
    (bool_not.comp (beq (snd H U) (fst H U).snd'.fst'))
  let ctx := fst H R
  let r := snd H R
  let p' := ctx.snd'
  let query := ctx.fst'.fst'.prod ((precision_poly.comp ctx.fst'.snd').prod (p'.fst'.prod (p'.snd'.prod r)))
  let newRows := mapWithInput (f:=fun (p : (Nat×State)×(Nat×Row)) r=>clear p.1.1 p.1.2.precision p.2.1 p.2.2 r)
    (data_poly.comp s) (clear_poly.comp query)
  let board := cons' (equation_poly.comp (arg.fst'.prod p.snd')) (learned_poly.comp s)
  exact state_mk_poly k filtered newRows board

attribute [local irreducible] half in
theorem half_step_poly : ComputableInPolyTime (fun p : Nat×State=>halfStep p.1 p.2) T S := by
  let n := fst U S
  let s := snd U S
  let rows := mapWithInput (f:=fun (p : Nat×State) r=>half p.1 r)
    (data_poly.comp s) (half_poly.comp ((fst T R).fst'.prod (snd T R)))
  exact state_mk_poly (unary_sub' (precision_poly.comp s) (const 1)) (remaining_poly.comp s)
    rows (learned_poly.comp s)

theorem odd_rhs_poly : ComputableInPolyTime oddRhs S B :=
  anyWithInput (test:=fun (_ : State) (r : Row)=>r.2%2==1) data_poly
    (beq (intBin_mod' (snd S R).snd' (const 2)) (const 1))

attribute [local irreducible] choose oddRhs pivotStep halfStep in
theorem step_poly : ComputableInPolyTime (fun p : Nat×State=>step p.1 p.2) T O := by
  let s := snd U S
  let p := choose_poly.comp s
  let stop := (optionSome S).comp s
  let half := (odd_rhs_poly.comp s).ite (const (encOut:=O) none) ((optionSome S).comp half_step_poly)
  let pivot := (optionSome S).comp pivot_poly
  let run := optionElimWithInput (body:=fun (p : Nat×State) x=>some (pivotStep p.1 p.2 x)) p half pivot
  apply ((beq (precision_poly.comp s) (const 0)).ite stop run).of_enc_eq
  intro p
  by_cases zero : p.2.precision=0
  · simp [step,zero]
  · cases h : choose p.2 <;> simp [step,zero,h]

attribute [local irreducible] step in
theorem tick_poly : ComputableInPolyTime (fun p : Nat×Option State=>tick p.1 p.2) (encPair U O) O := by
  apply (optionElimWithInput (body:=fun (p : Nat×Option State) s=>step p.1 s)
    (snd U O) (const (encOut:=O) none) (step_poly.comp ((fst (encPair U O) S).fst'.prod (snd (encPair U O) S)))).of_enc_eq
  intro p
  cases p.2 <;> rfl

attribute [local irreducible] reduce in
theorem initial_poly : ComputableInPolyTime (fun p : Nat×Nat×Rows=>initial p.1 p.2.1 p.2.2) Q S := by
  let n := fst U (encPair U Rs)
  let k := (snd U (encPair U Rs)).fst'
  let r := snd Q R
  let ctx := fst Q R
  let cells := mapWithInput (f:=fun (p : Nat×Nat×Rows) r=>reduce p.1 p.2.1 r)
    (snd U (encPair U Rs)).snd' (reduce_poly.comp (ctx.fst'.prod (ctx.snd'.fst'.prod r)))
  exact state_mk_poly k (unary_range' n) cells (const (encOut:=G) [])

#print axioms reduce_poly
#print axioms clear_poly
#print axioms half_poly
#print axioms choose_poly
#print axioms step_poly
#print axioms tick_poly
#print axioms initial_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic




