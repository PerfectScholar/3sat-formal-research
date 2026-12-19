import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2800000
attribute [local irreducible] ComputableInPolyTime

abbrev WR := encPair W R
abbrev Pk := encPair R Rs
abbrev J := encPair W Rs

theorem factor_poly : ComputableInPolyTime (fun p : Int×Int=>factor p.1 p.2) (encPair I I) I := by
  let m := fst I I
  let a := snd I I
  exact intBin_div' m (intBin_natCast.comp (binary_gcd' (intBin_natAbs.comp a) (intBin_natAbs.comp m)))

attribute [local irreducible] coeff factor in
theorem projected_raw_poly : ComputableInPolyTime (fun p : (Nat×Int×Nat)×Row=>projectedRaw p.1.1 p.1.2.1 p.1.2.2 p.2) WR R := by
  let cfg := fst W R
  let row := snd W R
  let f := factor_poly.comp (cfg.snd'.fst'.prod (coeff_poly.comp (row.prod cfg.snd'.snd')))
  let ctx := fst WR U
  let j := snd WR U
  let cell := (beq j (cfg.snd'.snd'.comp ctx)).ite (const (0:Int))
    (intBin_mul' (f.comp ctx) (coeff_poly.comp ((row.comp ctx).prod j)))
  let values := mapWithInput (f:=fun (p : (Nat×Int×Nat)×Row) j=>
    if j=p.1.2.2 then 0 else factor p.1.2.1 (coeff p.2 p.1.2.2)*coeff p.2 j)
    (unary_range' cfg.fst') (cell.of_enc_eq (encD:=I) (fun p=>by simp))
  exact values.prod (intBin_mul' f row.snd')

attribute [local irreducible] norm projectedRaw in
theorem projected_row_poly : ComputableInPolyTime (fun p : (Nat×Int×Nat)×Row=>projectedRow p.1.1 p.1.2.1 p.1.2.2 p.2) WR R :=
  norm_poly.comp ((fst W R).fst'.prod ((fst W R).snd'.fst'.prod projected_raw_poly))

theorem zero_row_poly : ComputableInPolyTime zeroRow U R := by
  let xs := mapWithInput (f:=fun (_ : Nat) (_ : Nat)=>(0:Int))
    (unary_range' (id' (encIn:=U))) (const (encOut:=I) 0)
  exact (xs.prod (const (encOut:=I) (0:Int))).of_enc_eq (fun n=>by simp [zeroRow,List.map_const'])

attribute [local irreducible] safePair in
theorem accumulate_poly : ComputableInPolyTime (fun p : ((Nat×Int×Nat)×Packed)×Row=>accumulate p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) (encPair (encPair W Pk) R) Pk := by
  let cfg := (fst (encPair W Pk) R).fst'
  let s := (fst (encPair W Pk) R).snd'
  let r := snd (encPair W Pk) R
  let pair := safe_pair_poly.comp (cfg.prod (s.fst'.prod r))
  let stage := pair.prod s.snd'
  exact ((fst PP Rs).fst'.prod (cons' (fst PP Rs).snd' (snd PP Rs))).comp stage

theorem accumulate_growth (n : Nat) (m : Int) (i : Nat) (s : Packed) (r : Row) :
    (Pk (accumulate n m i s r)).length≤(Pk s).length+4*rowCap n m.natAbs.size+2*(R r).length+2 := by
  by_cases pos : 0<m
  · have h := safe_pair_bound n m i (s.1,r) pos
    have a := row_size n m _ pos h.1
    have b := row_size n m _ pos h.2
    simp only [length_encPair] at a b
    simp only [accumulate,length_encPair,Rs,encList_cons,List.length_append,length_frame]
    omega
  · simp only [accumulate,safePair,ite_eq_right pos,length_encPair,Rs,encList_cons,List.length_append,length_frame]
    omega

attribute [local irreducible] zeroRow accumulate in
theorem prepare_poly : ComputableInPolyTime (fun p : (Nat×Int×Nat)×Rows=>prepare p.1.1 p.1.2.1 p.1.2.2 p.2) J Pk := by
  let cfg := fst W Rs
  let start := (zero_row_poly.comp cfg.fst').prod (const (encOut:=Rs) ([]:Rows))
  have step : ComputableInPolyTime (fun p : (((Nat×Int×Nat)×Rows)×Packed)×Row=>
    accumulate p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.2 p.2) (encPair (encPair J Pk) R) Pk := by
    let q := fst (encPair J Pk) R
    exact accumulate_poly.comp (((cfg.comp q.fst').prod q.snd').prod (snd (encPair J Pk) R))
  have n : PolyBounded (fun p : (Nat×Int×Nat)×Rows=>(J p).length) (fun p=>p.1.1) := by
    simpa [encUnary_apply] using cfg.fst'.polyBounded_length
  have k : PolyBounded (fun p : (Nat×Int×Nat)×Rows=>(J p).length) (fun p=>p.1.2.1.natAbs.size) := by
    simpa [encUnary_apply] using ((binary_size.comp (intBin_natAbs.comp cfg.snd'.fst')).polyBounded_length)
  have row : PolyBounded (fun p : (Nat×Int×Nat)×Rows=>(J p).length) (fun p=>rowCap p.1.1 p.1.2.1.natAbs.size) := by
    unfold rowCap
    exact (((PolyBounded.const 2).mul (n.mul (((PolyBounded.const 2).mul (k.add (.const 2))).add (.const 1)))).add k).add (.const 3)
  unfold prepare
  refine foldlWithInput_of_bounded_growth (encA:=R) (encL:=Rs) (encB:=Pk)
    (list:=Prod.snd) (step:=fun p : (Nat×Int×Nat)×Rows=>accumulate p.1.1 p.1.2.1 p.1.2.2)
    (growth:=fun p=>4*rowCap p.1.1 p.1.2.1.natAbs.size+2*(J p).length+2)
    start ⟨snd W Rs,step,inferInstance,inferInstance⟩
    ⟨(((PolyBounded.const 4).mul row).add ((PolyBounded.const 2).mul PolyBounded.self)).add (.const 2),?_⟩
  intro p s r rm
  have rlen := (length_le_encList_of_mem R rm).trans (length_le_encPair_right W Rs p)
  change (R r).length≤(J p).length at rlen
  exact (accumulate_growth _ _ _ s r).trans (by omega)

attribute [local irreducible] projectedRow prepare in
theorem eliminate_poly : ComputableInPolyTime (fun p : (Nat×Int×Nat)×Rows=>eliminate p.1.1 p.1.2.1 p.1.2.2 p.2) J Rs := by
  let stage := (fst W Rs).prod prepare_poly
  let cfg := fst W Pk
  let p := snd W Pk
  exact (cons' (projected_row_poly.comp (cfg.prod p.fst')) p.snd').comp stage

abbrev Input := Nat×Int×Rows
abbrev QI := encPair U (encPair I Rs)
abbrev Cfg := encPair U I
abbrev OS := Nat×Rows
abbrev EState := encPair U Rs

def outerConfig (p : Input) : Nat×Int := (p.1,max 1 p.2.1)

theorem outer_config_poly : ComputableInPolyTime outerConfig QI Cfg := by
  let m := (snd U (encPair I Rs)).fst'
  let clamp := (intBin_lt' m (const 1)).ite (const 1) m
  apply ((fst U (encPair I Rs)).prod clamp).of_enc_eq
  intro p
  by_cases h : p.2.1<1
  · simp [outerConfig,max_eq_left h.le,h]
  · simp [outerConfig,max_eq_right (le_of_not_gt h),h]

attribute [local irreducible] norm in
theorem initial_poly : ComputableInPolyTime (fun p : Input=>initial p.1 p.2.1 p.2.2) QI Rs := by
  let q := fst QI R
  let cell := norm_poly.comp (q.fst'.prod (q.snd'.fst'.prod (snd QI R)))
  exact mapWithInput (f:=fun (p : Input) r=>norm p.1 p.2.1 r) (snd U (encPair I Rs)).snd' cell

def outerInitial (p : Input) : OS :=
  (0,initial p.1 (outerConfig p).2 p.2.2)

attribute [local irreducible] initial outerConfig in
theorem outer_initial_poly : ComputableInPolyTime outerInitial QI EState :=
  (const (0:Nat)).prod (initial_poly.comp ((fst U (encPair I Rs)).prod (outer_config_poly.snd'.prod (snd U (encPair I Rs)).snd')))

def outerStep (c : Nat×Int) (s : OS) : OS :=
  (s.1+1,eliminate c.1 c.2 s.1 s.2)

attribute [local irreducible] eliminate in
theorem outer_step_poly : ComputableInPolyTime (fun p : (Nat×Int)×OS=>outerStep p.1 p.2) (encPair Cfg EState) EState := by
  let cfg := fst Cfg EState
  let s := snd Cfg EState
  exact (unary_add' s.fst' (const 1)).prod (eliminate_poly.comp ((cfg.fst'.prod (cfg.snd'.prod s.fst')).prod s.snd'))

theorem outer_replay (p : Input) (j : Nat) :
    (outerStep (outerConfig p))^[j] (outerInitial p)=(j,stages p.1 (outerConfig p).2 p.2.2 j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,stages_succ]; rfl

def storage (p : Input) : Nat :=
  2*p.1+(p.2.2.length+p.1)*(2*rowCap p.1 (outerConfig p).2.natAbs.size+1)+1

theorem outer_storage (p : Input) (j : Nat) (hj : j≤p.1) :
    (EState ((outerStep (outerConfig p))^[j] (outerInitial p))).length ≤ storage p := by
  rw [outer_replay,length_encPair,encUnary_apply,List.length_replicate]
  have pos : 0<(outerConfig p).2 := by simp [outerConfig]
  have rows := stages_bound p.1 (outerConfig p).2 p.2.2 j hj pos
  have h := length_encList_le R (stages p.1 (outerConfig p).2 p.2.2 j)
    (fun r rm=>row_size _ _ _ pos (rows r rm))
  rw [stages_count] at h
  change (Rs (stages p.1 (outerConfig p).2 p.2.2 j)).length ≤ _ at h
  have le := Nat.mul_le_mul_right (2*rowCap p.1 (outerConfig p).2.natAbs.size+1)
    (Nat.add_le_add_left hj p.2.2.length)
  unfold storage
  change 2*j+1+(Rs (stages p.1 (outerConfig p).2 p.2.2 j)).length ≤ _
  omega

theorem outer_storage_poly :
    PolyBounded (fun p : Input=>(QI p).length) storage := by
  have n : PolyBounded (fun p : Input=>(QI p).length) (fun p=>p.1) := by
    simpa [encUnary_apply] using (fst U (encPair I Rs)).polyBounded_length
  have k : PolyBounded (fun p : Input=>(QI p).length) (fun p=>(outerConfig p).2.natAbs.size) := by
    simpa [encUnary_apply] using ((binary_size.comp (intBin_natAbs.comp outer_config_poly.snd')).polyBounded_length)
  have rows : PolyBounded (fun p : Input=>(QI p).length) (fun p=>p.2.2.length) := by
    simpa [encUnary_apply] using ((length_list R).comp (snd U (encPair I Rs)).snd').polyBounded_length
  have row : PolyBounded (fun p : Input=>(QI p).length) (fun p=>rowCap p.1 (outerConfig p).2.natAbs.size) := by
    unfold rowCap
    exact (((PolyBounded.const 2).mul (n.mul (((PolyBounded.const 2).mul (k.add (.const 2))).add (.const 1)))).add k).add (.const 3)
  unfold storage
  exact (((PolyBounded.const 2).mul n).add ((rows.add n).mul (((PolyBounded.const 2).mul row).add (.const 1)))).add (.const 1)

attribute [local irreducible] outerStep outerConfig outerInitial in
theorem outer_poly : ComputableInPolyTime (fun p : Input=>(outerStep (outerConfig p))^[p.1] (outerInitial p)) QI EState :=
  ComputableInPolyTime.iterateWith outer_config_poly (fst U (encPair I Rs))
    outer_initial_poly outer_step_poly outer_storage_poly outer_storage

theorem solve_poly : ComputableInPolyTime (fun p : Input=>solve p.1 p.2.1 p.2.2) QI encBool := by
  let result := outer_poly.snd'
  let test := beq (snd Rs R).snd' (const (0:Int))
  let allRows := allWithInput (test:=fun (_ : Rows) r=>r.2==0) (id' (encIn:=Rs)) test
  let m := (snd U (encPair I Rs)).fst'
  apply ((intBin_lt' (const 0) m).ite (allRows.comp result) (const false)).of_enc_eq
  intro p
  by_cases pos : 0<p.2.1
  · simp [solve,pos,outer_replay]
    simp [outerConfig,max_eq_right (show 1≤p.2.1 by omega)]
  · simp [solve,pos]

#print axioms factor_poly
#print axioms projected_row_poly
#print axioms accumulate_growth
#print axioms prepare_poly
#print axioms eliminate_poly
#print axioms outer_storage
#print axioms outer_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular

