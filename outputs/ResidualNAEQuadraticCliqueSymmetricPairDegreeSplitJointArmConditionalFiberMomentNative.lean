import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmConditionalFiberMoment
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmConditionalSpinCountNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPivotModelNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev Is := encList I
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev M := encPair Ds Ws
private abbrev T := encPair I Ds
private abbrev Ts := encList T
private abbrev Q := encPair (encPair Is Ds) I
private abbrev A := encPair Q Ts

theorem conditional_product_term_poly :
    ComputableInPolyTime (fun p : ConditionalTerm×ConditionalTerm=>conditionalProductTerm p.1 p.2)
      (encPair T T) T := by
  let a := fst T T
  let b := snd T T
  exact (intBin_mul' a.fst' b.fst').prod (listAppend' a.snd' b.snd')

theorem conditional_product_poly :
    ComputableInPolyTime (fun p : ConditionalPolynomial×ConditionalPolynomial=>conditionalProduct p.1 p.2)
      (encPair Ts Ts) Ts := by
  let P := encPair Ts Ts
  let frame := fst P T
  let env := fst (encPair P T) T
  let b := snd (encPair P T) T
  let each := conditional_product_term_poly.comp (env.snd'.prod b)
  have inner : ComputableInPolyTime (fun p : (ConditionalPolynomial×ConditionalPolynomial)×ConditionalTerm=>
      p.1.2.map (conditionalProductTerm p.2)) (encPair P T) Ts :=
    mapWithInput (f := fun (p : (ConditionalPolynomial×ConditionalPolynomial)×ConditionalTerm) b=>
      conditionalProductTerm p.2 b) frame.snd' each
  let mapped := mapWithInput (f := fun (p : ConditionalPolynomial×ConditionalPolynomial) a=>
    p.2.map (conditionalProductTerm a)) (fst Ts Ts) inner
  exact ((flatten T).comp mapped).of_enc_eq (fun p=>by simp [conditionalProduct,List.flatMap_def])

theorem conditional_scale_poly :
    ComputableInPolyTime (fun p : Int×ConditionalPolynomial=>conditionalScale p.1 p.2) (encPair I Ts) Ts := by
  let env := fst (encPair I Ts) T
  let t := snd (encPair I Ts) T
  exact mapWithInput (f := fun (p : Int×ConditionalPolynomial) t=>(p.1*t.1,t.2))
    (snd I Ts) ((intBin_mul' env.fst' t.fst').prod t.snd')

theorem unary_condition_terms_poly : ComputableInPolyTime unaryConditionTerms D Ts := by
  let label := fst N I
  let coeff := snd N I
  let a := coeff.prod (cons' (label.prod (const (encOut:=I) (-1))) (const []))
  let b := coeff.prod (cons' (label.prod (const (encOut:=I) 1)) (const []))
  exact cons' a (cons' b (const []))

theorem bond_condition_terms_poly : ComputableInPolyTime bondConditionTerms W Ts := by
  let labels := fst (encPair N N) I
  let coeff := snd (encPair N N) I
  let neg := intBin_neg.comp coeff
  let pins (a b : Int) := cons' (labels.fst'.prod (const (encOut:=I) a))
    (cons' (labels.snd'.prod (const (encOut:=I) b)) (const []))
  exact cons' (coeff.prod (pins (-1) (-1))) (cons' (neg.prod (pins (-1) 1))
    (cons' (neg.prod (pins 1 (-1))) (cons' (coeff.prod (pins 1 1)) (const []))))

theorem energy_condition_terms_poly : ComputableInPolyTime energyConditionTerms M Ts := by
  let a := (flatten T).comp ((map unary_condition_terms_poly).comp (fst Ds Ws))
  let b := (flatten T).comp ((map bond_condition_terms_poly).comp (snd Ds Ws))
  exact (listAppend' a b).of_enc_eq (fun p=>by simp [energyConditionTerms,List.flatMap_def])

theorem linear_condition_terms_poly :
    ComputableInPolyTime (fun p : Int×Charges=>linearConditionTerms p.1 p.2)
      (encPair I Ds) Ts := by
  let frame := fst (encPair I Ds) D
  let d := snd (encPair I Ds) D
  let coef := intBin_mul' frame.fst' d.snd'
  let a := coef.prod (cons' (d.fst'.prod (const (encOut:=I) 1)) (const []))
  let b := (intBin_neg.comp coef).prod (cons' (d.fst'.prod (const (encOut:=I) (-1))) (const []))
  have each : ComputableInPolyTime (fun p : (Int×Charges)×(Nat×Int)=>
      [(p.1.1*p.2.2,[(p.2.1,1)]),(-p.1.1*p.2.2,[(p.2.1,-1)])]) (encPair (encPair I Ds) D) Ts :=
    (cons' a (cons' b (const []))).of_enc_eq (fun p=>by simp [neg_mul])
  let mapped := mapWithInput (f := fun (p : Int×Charges) d=>
      [(p.1*d.2,[(d.1,1)]),(-p.1*d.2,[(d.1,-1)])]) (snd I Ds) each
  exact ((flatten T).comp mapped).of_enc_eq (fun p=>by simp [linearConditionTerms,List.flatMap_def])

theorem conditional_fiber_term_score_poly :
    ComputableInPolyTime (fun p : (((List Int×Charges)×Int)×ConditionalPolynomial)×ConditionalTerm=>
      p.2.1*(computedFiberCount p.1.1.1.1 p.2.2 p.1.1.1.2 p.1.1.2:Int)) (encPair A T) I := by
  let env := fst A T
  let t := snd A T
  let ctx := env.fst'
  let keys := ctx.fst'.fst'
  let bs := ctx.fst'.snd'
  let q := ctx.snd'
  let count := computed_fiber_count_poly.comp (((keys.prod t.snd').prod bs).prod q)
  exact intBin_mul' t.fst' (intBin_natCast.comp count)

theorem conditional_fiber_sum_poly :
    ComputableInPolyTime (fun p : ((List Int×Charges)×Int)×ConditionalPolynomial=>
      conditionalFiberSum p.1.1.1 p.1.1.2 p.1.2 p.2) A I := by
  let each := mapWithInput (f := fun (p : ((List Int×Charges)×Int)×ConditionalPolynomial) t=>
    t.1*(computedFiberCount p.1.1.1 t.2 p.1.1.2 p.1.2:Int)) (snd Q Ts) conditional_fiber_term_score_poly
  exact intBin_sum.comp each

theorem conditional_fiber_zero_poly :
    ComputableInPolyTime (fun p : ((List Int×Charges)×Int)×ConditionalPolynomial=>
      conditionalFiberZero p.1.1.1 p.1.1.2 p.1.2 p.2) A B := by
  let ts := snd Q Ts
  let squared := conditional_product_poly.comp (ts.prod ts)
  let total := conditional_fiber_sum_poly.comp ((fst Q Ts).prod squared)
  exact beq total (const 0)

#print axioms energy_condition_terms_poly
#print axioms conditional_product_poly
#print axioms conditional_fiber_zero_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
