import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularColumn

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

abbrev PP := encPair R R
abbrev W := encPair U (encPair I U)
abbrev Query := (Nat×Int×Nat)×Pair
abbrev QP := encPair W PP
private abbrev NR := encPair U (encPair I R)
private abbrev D := encPair U (encPair I (encPair R R))
private abbrev SB := encPair U (encPair I (encPair I (encPair R R)))

attribute [local irreducible] coeff in
theorem norm_poly : ComputableInPolyTime (fun p : Nat×Int×Row=>norm p.1 p.2.1 p.2.2) NR R := by
  let ctx := fst NR U
  let i := snd NR U
  let m := ctx.snd'.fst'
  let cell := intBin_mod' (coeff_poly.comp (ctx.snd'.snd'.prod i)) m
  let values := mapWithInput (f:=fun (p : Nat×Int×Row) i=>coeff p.2.2 i%p.2.1)
    (unary_range' (fst U (encPair I R))) cell
  let p := snd U (encPair I R)
  exact values.prod (intBin_mod' p.snd'.snd' p.fst')

attribute [local irreducible] coeff in
theorem difference_poly : ComputableInPolyTime (fun p : Nat×Int×Row×Row=>difference p.1 p.2.1 p.2.2.1 p.2.2.2) D R := by
  let ctx := fst D U
  let i := snd D U
  let q := ctx.snd'.fst'
  let p := ctx.snd'.snd'.fst'
  let r := ctx.snd'.snd'.snd'
  let cell := intBin_sub' (coeff_poly.comp (p.prod i)) (intBin_mul' q (coeff_poly.comp (r.prod i)))
  let values := mapWithInput (f:=fun (p : Nat×Int×Row×Row) i=>coeff p.2.2.1 i-p.2.1*coeff p.2.2.2 i)
    (unary_range' (fst U (encPair I (encPair R R)))) cell
  let p := snd U (encPair I (encPair R R))
  exact values.prod (intBin_sub' p.snd'.fst'.snd' (intBin_mul' p.fst' p.snd'.snd'.snd'))

attribute [local irreducible] norm difference in
theorem sub_row_poly : ComputableInPolyTime (fun p : Nat×Int×Int×Row×Row=>subRow p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) SB R := by
  let n := fst U (encPair I (encPair I (encPair R R)))
  let arg := snd U (encPair I (encPair I (encPair R R)))
  exact norm_poly.comp (n.prod (arg.fst'.prod (difference_poly.comp (n.prod arg.snd'))))

attribute [local irreducible] coeff subRow in
theorem pair_step_poly : ComputableInPolyTime (fun p : Query=>pairStep p.1.1 p.1.2.1 p.1.2.2 p.2) QP PP := by
  let cfg := fst W PP
  let p := snd W PP
  let a := coeff_poly.comp (p.fst'.prod cfg.snd'.snd')
  let b := coeff_poly.comp (p.snd'.prod cfg.snd'.snd')
  let next := sub_row_poly.comp (cfg.fst'.prod (cfg.snd'.fst'.prod ((intBin_div' a b).prod p)))
  apply ((beq b (const 0)).ite p (p.snd'.prod next)).of_enc_eq
  intro x
  simp [pairStep]

def rowCap (n k : Nat) : Nat := 2*(n*(2*(k+2)+1))+k+3
def pairCap (n k : Nat) : Nat := 3*rowCap n k+1

theorem row_size (n : Nat) (m : Int) (r : Row) (pos : 0<m) (fit : Bounded n m r) :
    (R r).length≤rowCap n m.natAbs.size := by
  have bits (x : Int) (h : 0≤x ∧ x<m) : (I x).length≤m.natAbs.size+2 := by
    have castX : (x.natAbs:Int)=x := Int.natAbs_of_nonneg h.1
    have castM : (m.natAbs:Int)=m := Int.natAbs_of_nonneg pos.le
    have xlt : x.natAbs<m.natAbs := by exact_mod_cast (show (x.natAbs:Int)<(m.natAbs:Int) by rw [castX,castM]; exact h.2)
    have size := Nat.size_le.mpr (xlt.trans (Nat.lt_size_self m.natAbs))
    rw [length_encIntBin]
    omega
  have code := length_encList_le I r.1 (fun x h=>bits x (fit.2.1 x h))
  have rhs := bits r.2 fit.2.2
  rw [fit.1] at code
  change (Is r.1).length≤n*(2*(m.natAbs.size+2)+1) at code
  rw [length_encPair]
  unfold rowCap
  omega

theorem pair_size (n : Nat) (m : Int) (p : Pair) (pos : 0<m) (fit : PairBound n m p) :
    (PP p).length≤pairCap n m.natAbs.size := by
  have a := row_size n m p.1 pos fit.1
  have b := row_size n m p.2 pos fit.2
  rw [length_encPair]
  unfold pairCap
  omega

def workConfig (p : Query) : Nat×Int×Nat := (p.1.1,max 1 p.1.2.1,p.1.2.2)

def workInitial (p : Query) : Pair :=
  let h := workConfig p
  (norm h.1 h.2.1 p.2.1,norm h.1 h.2.1 p.2.2)

theorem work_config_poly : ComputableInPolyTime workConfig QP W := by
  let q := fst W PP
  let clamped := (intBin_lt' q.snd'.fst' (const 1)).ite (const 1) q.snd'.fst'
  apply (q.fst'.prod (clamped.prod q.snd'.snd')).of_enc_eq
  intro p
  congr 2
  by_cases h : p.1.2.1 < 1
  · simp [workConfig, max_eq_left (le_of_lt h), h]
  · simp [workConfig, max_eq_right (le_of_not_gt h), h]

attribute [local irreducible] norm workConfig in
theorem work_initial_poly : ComputableInPolyTime workInitial QP PP := by
  let cfg := work_config_poly
  let pair := snd W PP
  let a := norm_poly.comp (cfg.fst'.prod (cfg.snd'.fst'.prod pair.fst'))
  let b := norm_poly.comp (cfg.fst'.prod (cfg.snd'.fst'.prod pair.snd'))
  exact a.prod b

theorem work_size (p : Query) (j : Nat) :
    (PP ((fun s=>pairStep (workConfig p).1 (workConfig p).2.1 (workConfig p).2.2 s)^[j] (workInitial p))).length
      ≤pairCap (workConfig p).1 (workConfig p).2.1.natAbs.size := by
  let cfg := workConfig p
  have pos : 0<cfg.2.1 := by dsimp [cfg,workConfig]; omega
  have fit : PairBound cfg.1 cfg.2.1 (workInitial p) :=
    ⟨norm_bounded _ _ pos _,norm_bounded _ _ pos _⟩
  exact pair_size _ _ _ pos (pair_iterate_bounded _ _ _ _ pos fit j)

private theorem work_storage_poly : PolyBounded (fun p : Query=>(QP p).length)
    (fun p=>pairCap (workConfig p).1 (workConfig p).2.1.natAbs.size) := by
  let cfg := work_config_poly
  have n : PolyBounded (fun p : Query=>(QP p).length) (fun p=>(workConfig p).1) := by
    simpa [encUnary_apply] using cfg.fst'.polyBounded_length
  have k : PolyBounded (fun p : Query=>(QP p).length) (fun p=>(workConfig p).2.1.natAbs.size) := by
    simpa [encUnary_apply] using ((binary_size.comp (intBin_natAbs.comp cfg.snd'.fst')).polyBounded_length)
  unfold pairCap rowCap
  let row := (((PolyBounded.const 2).mul (n.mul (((PolyBounded.const 2).mul (k.add (.const 2))).add (.const 1)))).add k).add (.const 3)
  exact ((PolyBounded.const 3).mul row).add (.const 1)

attribute [local irreducible] pairStep workConfig workInitial in
theorem work_pair_poly : ComputableInPolyTime (fun p : Query=>workPair p.1.1 p.1.2.1 p.1.2.2 p.2) QP PP := by
  let bits := binary_size.comp (intBin_natAbs.comp work_config_poly.snd'.fst')
  let count := unary_mul' (const 2) bits
  have native := ComputableInPolyTime.iterateWith (step:=fun (p : Nat×Int×Nat) s=>pairStep p.1 p.2.1 p.2.2 s)
    work_config_poly count work_initial_poly pair_step_poly work_storage_poly (fun p j _=>work_size p j)
  apply native.of_enc_eq
  intro p
  simp [workPair,pairSolve,workConfig,workInitial,Function.comp_def]

attribute [local irreducible] workPair in
theorem safe_pair_poly : ComputableInPolyTime (fun p : Query=>safePair p.1.1 p.1.2.1 p.1.2.2 p.2) QP PP := by
  let m := (fst W PP).snd'.fst'
  exact ((intBin_lt' (const 0) m).ite work_pair_poly (snd W PP)).of_enc_eq (fun p=>by simp [safePair])

#print axioms norm_poly
#print axioms difference_poly
#print axioms sub_row_poly
#print axioms pair_step_poly
#print axioms row_size
#print axioms work_pair_poly
#print axioms safe_pair_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular


