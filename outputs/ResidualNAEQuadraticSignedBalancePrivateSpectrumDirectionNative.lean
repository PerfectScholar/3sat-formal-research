import ResidualNAEQuadraticSignedBalancePrivateSpectrumDirection

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Direction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encVertices)
open Gram (Vector Weight)
open Global (MaskRow MaskState encMaskRow encMaskRows encMaskState)
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev Ns := encList N
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev W := encPair N I
abbrev encVector := encList W
private abbrev V := encVector
abbrev encTallyRow := encPair V Is
abbrev encTallyRows := encList encTallyRow
abbrev encTallyState := encPair XORSAT.encoding encTallyRows
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev G := XORSAT.encoding
private abbrev Q := encPair Ts V

theorem sorted_poly : ComputableInPolyTime sorted V V := by
  let x := (fst (encPair V W) W).snd'
  let y := snd (encPair V W) W
  exact insertionSortWithInput (r:=fun (_ : Vector) a b=>a.1≤b.1) id' (binary_le' x.fst' y.fst')

theorem negate_poly : ComputableInPolyTime negate V V := map ((fst N I).prod (intBin_neg.comp (snd N I)))

theorem prepared_poly : ComputableInPolyTime prepared V V := sorted_poly.comp PrimitiveModFour.primitive_poly

theorem reverse_sign_poly : ComputableInPolyTime reverseSign V B := by
  let pivot := (headD (encA:=W) (0,0)).comp prepared_poly
  exact intBin_lt' pivot.snd' (const 0)

theorem direction_poly : ComputableInPolyTime direction V V :=
  reverse_sign_poly.ite (negate_poly.comp prepared_poly) prepared_poly

theorem factor_poly : ComputableInPolyTime factor V I := by
  let d := intBin_natCast.comp PrimitiveModFour.scale_poly
  exact reverse_sign_poly.ite (intBin_neg.comp d) d

theorem values_poly : ComputableInPolyTime values encMaskRow Is := by
  let q := fst encMaskRow N
  let len := intBin_natCast.comp ((length_list_binary L).comp q.fst')
  let count := intBin_natCast.comp (snd encMaskRow N)
  exact mapWithInput (f:=fun (r : MaskRow) (c : Nat)=>2*(c:Int)-(r.1.length:Int)) (snd R Ns)
    (intBin_sub' (intBin_mul' (const 2) count) len)

theorem scaled_domain_poly : ComputableInPolyTime (fun q : List Int×Int=>scaledDomain q.1 q.2)
    (encPair Is I) Is := by
  let X := encPair Is I
  let z := snd X I
  let d := (fst X I).snd'
  let accepted := filterWithInput (test:=fun (q : List Int×Int) z=>z%q.2==0)
    (fst Is I) (beq (intBin_mod' z d) (const 0))
  exact mapWithInput (f:=fun (q : List Int×Int) z=>z/q.2) accepted (intBin_div' z d)

theorem normalize_poly : ComputableInPolyTime normalize encMaskRow T := by
  let v := Gram.vector_poly.comp (fst R Ns)
  exact (direction_poly.comp v).prod (scaled_domain_poly.comp (values_poly.prod (factor_poly.comp v)))

theorem group_poly : ComputableInPolyTime (fun q : TallyRows×Vector=>group q.1 q.2) Q Ts := by
  let key := (fst Q T).snd'
  exact filterWithInput (test:=fun (q : TallyRows×Vector) r=>r.1==q.2) (fst Ts V) (beq (snd Q T).fst' key)

theorem keys_poly : ComputableInPolyTime keys Ts (encList V) :=
  (AutarkyProfile.dedup_poly V).comp (map (fst V Is))

private theorem all_contains_poly : ComputableInPolyTime
    (fun p : TallyRows×Int=>p.1.all fun r=>r.2.contains p.2) (encPair Ts I) B := by
  let X := encPair Ts I
  exact allWithInput (test:=fun (p : TallyRows×Int) r=>r.2.contains p.2) (fst Ts I)
    (contains (snd X T).snd' (fst X T).snd')

theorem intersection_poly : ComputableInPolyTime (fun q : TallyRows×Vector=>intersection q.1 q.2) Q Is := by
  let union := (AutarkyProfile.dedup_poly I).comp ((flatten I).comp (map (snd V Is)))
  let test := all_contains_poly
  let finish := filterWithInput (test:=fun (rs : TallyRows) z=>rs.all fun r=>r.2.contains z) union test
  refine (finish.comp group_poly).of_enc_eq ?_
  intro q
  simp [intersection,List.flatMap_def,Function.comp_apply]

theorem fuse_poly : ComputableInPolyTime fuse Ts Ts :=
  mapWithInput (f:=fun (rs : TallyRows) v=>(v,intersection rs v)) keys_poly ((snd Ts V).prod intersection_poly)

theorem reduce_poly : ComputableInPolyTime reduce encMaskState encTallyState :=
  (fst G encMaskRows).prod (fuse_poly.comp ((map normalize_poly).comp (snd G encMaskRows)))

#print axioms direction_poly
#print axioms normalize_poly
#print axioms intersection_poly
#print axioms reduce_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Direction
