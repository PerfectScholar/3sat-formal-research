import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorProgression

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Progression

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Factor (Domain Code minimum_poly full_poly)
set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev P := encPair Is I
private abbrev Q := encPair I N
private abbrev T := encPair I (encPair I U)
private abbrev S := encPair Is T
private abbrev C := encPair I Is
private abbrev O := encOption C

theorem pieces_poly : ComputableInPolyTime (fun p : Int×Nat=>pieces p.1 p.2) Q Is := by
  let ns := unary_range' (binary_size.comp (snd I N))
  let ctx := fst Q U
  let j := snd Q U
  let left := binary_div' ctx.snd' (binary_pow' (const 2) j)
  let right := binary_div' ctx.snd' (binary_pow' (const 2) (unary_add' j (const 1)))
  let weight := intBin_mul' ctx.fst' (intBin_natCast.comp (binary_sub' left right))
  exact mapWithInput (f:=fun (p : Int×Nat) j=>p.1*((p.2/2^j-p.2/2^(j+1):Nat):Int)) ns weight

theorem grid_poly : ComputableInPolyTime (fun p : Int×Int×Nat=>grid p.1 p.2.1 p.2.2) T Is := by
  let ctx := fst T U
  let j := intBin_natCast.comp (unary_to_binary.comp (snd T U))
  let ns := unary_range' (unary_add' ((snd I (encPair I U)).snd') (const 1))
  let value := intBin_add' ctx.fst' (intBin_mul' ctx.snd'.fst' j)
  exact mapWithInput (f:=fun (p : Int×Int×Nat) (j : Nat)=>p.1+p.2.1*(j:Int)) ns value

attribute [local irreducible] Factor.minimum in
theorem stride_poly : ComputableInPolyTime (fun p : Domain×Int=>stride p.1 p.2) P I := by
  let nonbase := filterWithInput (test:=fun (p : Domain×Int) z=>z != p.2)
    (fst Is I) (bool_not.comp (beq (snd P I) (fst P I).snd'))
  let next := minimum_poly.comp nonbase
  let value := optionElimWithInput (body:=fun (_ : Domain×Int) x=>x) next (snd Is I) (snd P I)
  apply (intBin_sub' value (snd Is I)).of_enc_eq
  intro p
  cases h : Factor.minimum (p.1.filter (fun z=>z != p.2)) <;> simp [stride,h]

theorem span_count_poly : ComputableInPolyTime spanCount Is U :=
  unary_sub' ((length_list I).comp (AutarkyProfile.dedup_poly I)) (const 1)

theorem check_grid_poly : ComputableInPolyTime (fun p : Domain×Domain=>checkGrid p.1 p.2) (encPair Is Is) B :=
  bool_and' full_poly (full_poly.comp ((snd Is Is).prod (fst Is Is)))

attribute [local irreducible] stride spanCount checkGrid grid pieces Factor.minimum in
theorem recognize_poly : ComputableInPolyTime recognize Is O := by
  let args := (snd Is I).prod (stride_poly.prod (span_count_poly.comp (fst Is I)))
  let stage := (fst Is I).prod args
  let ds := fst Is T
  let q := snd Is T
  let good := check_grid_poly.comp (ds.prod (grid_poly.comp q))
  let code := (optionSome C).comp (q.fst'.prod (pieces_poly.comp (q.snd'.fst'.prod (unary_to_binary.comp q.snd'.snd'))))
  let answer := (good.ite code (const (encOut:=O) none)).comp stage
  apply (optionElimWithInput (body:=fun ds b=>let d:=stride ds b
    let m:=spanCount ds
    if checkGrid ds (grid b d m) then some (b,pieces d m) else none)
    minimum_poly (const (encOut:=O) none) answer).of_enc_eq
  intro ds
  cases h : Factor.minimum ds <;> simp [recognize,h]

#print axioms pieces_poly
#print axioms grid_poly
#print axioms stride_poly
#print axioms span_count_poly
#print axioms recognize_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Progression

