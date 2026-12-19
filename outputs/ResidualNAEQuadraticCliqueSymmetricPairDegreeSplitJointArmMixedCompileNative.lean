import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmMixedCompile
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignScopeNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev Ns := encList N
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev M := encPair Ds Ws
private abbrev H := encPair M I
private abbrev A := encPair Ns D
private abbrev C := encPair (encPair I Ds) Ds
private abbrev E := encPair Ns W
private abbrev P := encPair Ns M
private abbrev G := encPair Ns H

theorem mixed_wires_poly :
    ComputableInPolyTime (fun p : List Nat×Nat=>mixedWires p.1 p.2) (encPair Ns N) Ds := by
  let signed := contains (fst Ns N) (snd Ns N)
  let x := binary_mul' (const 2) (snd Ns N)
  let y := binary_add' x (const 1)
  let sign := cons' (x.prod (const (encOut:=I) 2)) (const [])
  let ternary := cons' (x.prod (const (encOut:=I) 1)) (cons' (y.prod (const (encOut:=I) (-1))) (const []))
  exact signed.ite sign ternary

theorem mixed_unary_rows_poly :
    ComputableInPolyTime (fun p : List Nat×(Nat×Int)=>mixedUnaryRows p.1 p.2) A Ws := by
  let d := snd Ns D
  let signed := contains (fst Ns D) d.fst'
  let x := binary_mul' (const 2) d.fst'
  let y := binary_add' x (const 1)
  let row := (x.prod y).prod (intBin_mul' (const (-2)) d.snd')
  exact signed.ite (const []) (cons' row (const []))

theorem mixed_unary_constant_poly :
    ComputableInPolyTime (fun p : List Nat×(Nat×Int)=>mixedUnaryConstant p.1 p.2) A I := by
  let d := snd Ns D
  let signed := contains (fst Ns D) d.fst'
  exact signed.ite (intBin_mul' (const 4) d.snd') (intBin_mul' (const 2) d.snd')

theorem mixed_cross_rows_poly :
    ComputableInPolyTime (fun p : (Int×Charges)×Charges=>mixedCrossRows p.1.1 p.1.2 p.2) C Ws := by
  let frame := fst (encPair C D) D
  let l := frame.snd'
  let r := snd (encPair C D) D
  let w := frame.fst'.fst'.fst'
  let row := (l.fst'.prod r.fst').prod (intBin_mul' (intBin_mul' w l.snd') r.snd')
  have inner : ComputableInPolyTime (fun p : ((Int×Charges)×Charges)×(Nat×Int)=>
      p.1.2.map fun r=>((p.2.1,r.1),p.1.1.1*p.2.2*r.2)) (encPair C D) Ws :=
    mapWithInput (f:=fun (p : ((Int×Charges)×Charges)×(Nat×Int)) r=>((p.2.1,r.1),p.1.1.1*p.2.2*r.2))
      (fst C D).snd' row
  exact flatMapWithInput (f:=fun (p : (Int×Charges)×Charges) l=>p.2.map fun r=>((l.1,r.1),p.1.1*l.2*r.2))
    (fst (encPair I Ds) Ds).snd' inner

theorem mixed_bond_rows_poly :
    ComputableInPolyTime (fun p : List Nat×Coupling=>mixedBondRows p.1 p.2) E Ws := by
  let ns := fst Ns W
  let b := snd Ns W
  let ls := mixed_wires_poly.comp (ns.prod b.fst'.fst')
  let rs := mixed_wires_poly.comp (ns.prod b.fst'.snd')
  exact mixed_cross_rows_poly.comp ((b.snd'.prod ls).prod rs)

theorem mixed_compile_poly :
    ComputableInPolyTime (fun p : List Nat×Model=>mixedCompile p.1 p.2) P Ws := by
  let frame := fst Ns M
  let m := snd Ns M
  let units := flatMapWithInput (f:=fun (p : List Nat×Model) d=>mixedUnaryRows p.1 d) m.fst'
    (mixed_unary_rows_poly.comp (((fst P D).fst').prod (snd P D)))
  let links := flatMapWithInput (f:=fun (p : List Nat×Model) w=>mixedBondRows p.1 w) m.snd'
    (mixed_bond_rows_poly.comp (((fst P W).fst').prod (snd P W)))
  exact listAppend' units links

theorem mixed_constant_poly :
    ComputableInPolyTime (fun p : List Nat×Charges=>mixedConstant p.1 p.2) (encPair Ns Ds) I :=
  intBin_sum.comp (mapWithInput (f:=fun (p : List Nat×Charges) d=>mixedUnaryConstant p.1 d)
    (snd Ns Ds) (mixed_unary_constant_poly.comp (((fst (encPair Ns Ds) D).fst').prod (snd (encPair Ns Ds) D))))

theorem mixed_energy_poly :
    ComputableInPolyTime (fun p : List Nat×ThresholdModel=>mixedEnergy p.1 p.2) G encEnergy := by
  let ns := fst Ns H
  let q := snd Ns H
  let m := q.fst'
  let constCost := mixed_constant_poly.comp (ns.prod m.fst')
  let target := intBin_sub' (intBin_sub' (intBin_mul' (const 4) q.snd') constCost) (const 1)
  exact target.prod (mixed_compile_poly.comp (ns.prod m))

theorem mixed_closure_energy_poly :
    ComputableInPolyTime (fun p : ThresholdModel=>mixedEnergy (scopeClosure p.1) p) H encEnergy :=
  mixed_energy_poly.comp ((scope_closure_poly.comp (fst M I)).prod id')

theorem mixed_closure_reduction :
    ∃ convert : ThresholdModel→Energy, ComputableInPolyTime convert H encEnergy ∧
      ∀ p, Iteration.Feasible (convert p)↔∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2 :=
  ⟨fun p=>mixedEnergy (scopeClosure p.1) p,mixed_closure_energy_poly,mixed_closure_energy_exact⟩

#print axioms mixed_compile_poly
#print axioms mixed_closure_energy_poly
#print axioms mixed_closure_reduction

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
