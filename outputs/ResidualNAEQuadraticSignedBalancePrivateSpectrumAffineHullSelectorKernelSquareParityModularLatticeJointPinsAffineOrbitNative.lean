import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPinsAffineOrbitBound

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3800000
attribute [local irreducible] ComputableInPolyTime

abbrev Cfg := encPair U N
abbrev KeepInput := (Nat×Nat)×Points×Point
abbrev EK := encPair Cfg (encPair PBS PB)

theorem normalize_poly : ComputableInPolyTime (fun p : Nat×Point=>normalize p.1 p.2) (encPair U PB) PB := by
  let q := fst (encPair U PB) U
  let i := snd (encPair U PB) U
  exact mapWithInput (f:=fun (p : Nat×Point) i=>p.2.getD i false)
    (unary_range' (fst U PB)) (listGetDWithInput q.snd' i false)

theorem flip_poly : ComputableInPolyTime (fun p : Nat×Point×Point=>flip p.1 p.2.1 p.2.2) (encPair U (encPair PB PB)) PB := by
  let F := encPair U (encPair PB PB)
  let q := fst F U
  let i := snd F U
  let a := listGetDWithInput q.snd'.snd' i false
  let b := listGetDWithInput q.snd'.fst' i false
  exact mapWithInput (f:=fun (p : Nat×Point×Point) i=>p.2.2.getD i false ^^ p.2.1.getD i false)
    (unary_range' (fst U (encPair PB PB))) (bool_xor.comp (a.prod b))

theorem aug_cell_poly : ComputableInPolyTime (fun p : Nat×Point×Nat=>augCell p.1 p.2.1 p.2.2) (encPair U (encPair PB U)) I := by
  let p := snd U (encPair PB U)
  let n := fst U (encPair PB U)
  let b := listGetDWithInput p.fst' p.snd' false
  let t := b.ite (const (encOut:=I) 1) (const 0)
  exact ((unary_lt' p.snd' n).ite t (const 1)).of_enc_eq (fun p=>by simp [augCell,PrimitiveModFour.truth])

abbrev SpanInput := Nat×Points×Point
abbrev ES := encPair U (encPair PBS PB)

attribute [local irreducible] augCell in
theorem span_rows_poly : ComputableInPolyTime (fun p : SpanInput=>spanRows p.1 p.2.1 p.2.2) ES Rs := by
  let q := fst ES U
  let j := snd ES U
  let ctx := fst (encPair ES U) PB
  let v := snd (encPair ES U) PB
  let cell := aug_cell_poly.comp (ctx.fst'.fst'.prod (v.prod ctx.snd'))
  let values := mapWithInput (f:=fun (p : SpanInput×Nat) q=>augCell p.1.1 q p.2) q.snd'.fst' cell
  let rhs := aug_cell_poly.comp (q.fst'.prod (q.snd'.snd'.prod j))
  let row := values.prod rhs
  exact mapWithInput (f:=fun (p : SpanInput) j=>(p.2.1.map (fun q=>augCell p.1 q j),augCell p.1 p.2.2 j))
    (unary_range' (unary_add' (fst U (encPair PBS PB)) (const 1))) row

attribute [local irreducible] spanRows rationalCheck solve in
theorem known_test_poly : ComputableInPolyTime (fun p : KeepInput=>knownTest p.1.1 p.1.2 p.2.1 p.2.2) EK encBool := by
  let cfg := fst Cfg (encPair PBS PB)
  let data := snd Cfg (encPair PBS PB)
  let rs := span_rows_poly.comp (cfg.fst'.prod data)
  let dim := (length_list PB).comp data.fst'
  let rational := rational_check_poly.comp (dim.prod rs)
  let modular := solve_poly.comp (dim.prod ((intBin_natCast.comp cfg.snd').prod rs))
  exact bool_and' rational modular

attribute [local irreducible] knownTest in
theorem retain_poly : ComputableInPolyTime (fun p : KeepInput=>retain p.1.1 p.1.2 p.2.1 p.2.2) EK PBS := by
  let p := snd Cfg (encPair PBS PB)
  exact known_test_poly.ite p.fst' (cons' p.snd' p.fst')

theorem retain_raw_growth (n m : Nat) (ps : Points) (p : Point) (width : p.length=n) :
    (PBS (retain n m ps p)).length≤(PBS ps).length+6*n+1 := by
  unfold retain
  split
  · omega
  · have bits : (PB p).length≤3*n := by
      have bit (b : Bool) : (encBool b).length≤1 := by cases b <;> decide
      have h := length_encList_le encBool p (fun b _=>bit b)
      simpa [width,mul_comm,PB] using h
    simp only [PBS,encList_cons,List.length_append,length_frame]
    omega

attribute [local irreducible] flip retain in
theorem step_poly : ComputableInPolyTime (fun p : KeepInput=>step p.1.1 p.1.2 p.2.1 p.2.2) EK PBS := by
  let cfg := fst Cfg (encPair PBS PB)
  let data := snd Cfg (encPair PBS PB)
  let q := fst EK PB
  let v := snd EK PB
  let flipped := flip_poly.comp (q.fst'.fst'.prod (q.snd'.snd'.prod v))
  let candidates := mapWithInput (f:=fun (p : KeepInput) v=>flip p.1.1 p.2.2 v) data.fst' flipped
  have callback : ComputableInPolyTime (fun p : (KeepInput×Points)×Point=>retain p.1.1.1.1 p.1.1.1.2 p.1.2 p.2)
      (encPair (encPair EK PBS) PB) PBS := by
    let q := fst (encPair EK PBS) PB
    exact retain_poly.comp (q.fst'.fst'.prod (q.snd'.prod (snd (encPair EK PBS) PB)))
  have n : PolyBounded (fun p : KeepInput=>(EK p).length) (fun p=>p.1.1) := by
    simpa [encUnary_apply] using cfg.fst'.polyBounded_length
  unfold step
  refine foldlWithInput_of_bounded_growth (encA:=PB) (encL:=PBS) (encB:=PBS)
    (list:=fun p : KeepInput=>p.2.1.map (flip p.1.1 p.2.2))
    (step:=fun p : KeepInput=>retain p.1.1 p.1.2) (growth:=fun p=>6*p.1.1+1)
    data.fst' ⟨candidates,callback,inferInstance,inferInstance⟩
    ⟨((PolyBounded.const 6).mul n).add (.const 1),?_⟩
  intro p kept v vm
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp vm
  have h : (flip p.1.1 p.2.2 old).length=p.1.1 := by simp [flip]
  have le := retain_raw_growth p.1.1 p.1.2 kept _ h
  omega

abbrev BuildInput := (Nat×Nat)×Point×Points
abbrev EB := encPair Cfg (encPair PB PBS)

def safeBuild (n m : Nat) (base : Point) (moves : Points) : Points :=
  build n (max 1 m) base moves

attribute [local irreducible] normalize step in
theorem safe_build_poly : ComputableInPolyTime (fun p : BuildInput=>safeBuild p.1.1 p.1.2 p.2.1 p.2.2) EB PBS := by
  let cfg := fst Cfg (encPair PB PBS)
  let data := snd Cfg (encPair PB PBS)
  let n := cfg.fst'
  let m := binary_max' (const 1) cfg.snd'
  let start := cons' (normalize_poly.comp (n.prod data.fst')) (const (encOut:=PBS) [])
  have callback : ComputableInPolyTime (fun p : (BuildInput×Points)×Point=>step p.1.1.1.1 (max 1 p.1.1.1.2) p.1.2 p.2)
      (encPair (encPair EB PBS) PB) PBS := by
    let q := fst (encPair EB PBS) PB
    exact step_poly.comp (((n.comp q.fst').prod (m.comp q.fst')).prod (q.snd'.prod (snd (encPair EB PBS) PB)))
  have hn : PolyBounded (fun p : BuildInput=>(EB p).length) (fun p=>p.1.1) := by
    simpa [encUnary_apply] using n.polyBounded_length
  have hm : PolyBounded (fun p : BuildInput=>(EB p).length) (fun p=>(max 1 p.1.2).size) := by
    simpa [encUnary_apply] using (binary_size.comp m).polyBounded_length
  have hcap : PolyBounded (fun p : BuildInput=>(EB p).length) (fun p=>cap p.1.1 (max 1 p.1.2)) := by
    unfold cap
    exact (hn.add (.const 1)).add ((hn.add (.const 1)).mul hm)
  unfold safeBuild build
  refine foldlWithInput_of_bounded_growth (encA:=PB) (encL:=PBS) (encB:=PBS)
    (list:=fun p : BuildInput=>p.2.2) (step:=fun p : BuildInput=>step p.1.1 (max 1 p.1.2))
    (growth:=fun p=>cap p.1.1 (max 1 p.1.2)*(6*p.1.1+1))
    start ⟨data.snd',callback,inferInstance,inferInstance⟩
    ⟨hcap.mul (((PolyBounded.const 6).mul hn).add (.const 1)),?_⟩
  intro p kept g _
  exact step_storage p.1.1 (max 1 p.1.2) kept g (by omega)

#print axioms normalize_poly
#print axioms flip_poly
#print axioms span_rows_poly
#print axioms known_test_poly
#print axioms retain_poly
#print axioms step_poly
#print axioms safe_build_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit

