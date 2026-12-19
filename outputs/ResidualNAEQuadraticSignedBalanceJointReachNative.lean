import ResidualNAEQuadraticSignedBalanceJointReach

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.JointReach

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CliqueBalance.Recover.Scaled (decide_sums_poly)
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev L := encPair N B
private abbrev Ls := encList L
private abbrev Ns := encList N
private abbrev W := encPair N I
private abbrev Ws := encList W
private abbrev J := encPair Ls Ls
private abbrev Q := encPair Ns I

theorem base_poly : ComputableInPolyTime base Ls N :=
  binary_add' (length_list_binary L) (const 2)

theorem base_unary_poly : ComputableInPolyTime base Ls U :=
  unary_add' (length_list L) (const 2)

theorem scope_poly : ComputableInPolyTime (fun p : Vertices×Vertices=>scope p.1 p.2) J Ns :=
  (AutarkyProfile.dedup_poly N).comp ((map (fst N B)).comp (listAppend' (fst Ls Ls) (snd Ls Ls)))

theorem packed_weight_poly : ComputableInPolyTime
    (fun p : (Vertices×Vertices)×Nat=>packedWeight p.1.1 p.1.2 p.2) (encPair J N) I := by
  let p := fst J N
  let v := snd J N
  let left := Gram.coefficient_poly.comp (p.fst'.prod v)
  let right := Gram.coefficient_poly.comp (p.snd'.prod v)
  let scale := intBin_natCast.comp (base_poly.comp p.snd')
  exact intBin_add' (intBin_mul' scale left) right

attribute [local irreducible] packedWeight in
theorem packed_poly : ComputableInPolyTime (fun p : Vertices×Vertices=>packed p.1 p.2) J Ws :=
  mapWithInput (f:=fun (p : Vertices×Vertices) v=>(v,packedWeight p.1 p.2 v))
    scope_poly ((snd J N).prod packed_weight_poly)

theorem cap_poly : ComputableInPolyTime (fun p : Vertices×Vertices=>cap p.1 p.2) J U :=
  unary_add' (unary_mul' (base_unary_poly.comp (snd Ls Ls)) ((length_list L).comp (fst Ls Ls)))
    ((length_list L).comp (snd Ls Ls))

theorem query_poly : ComputableInPolyTime (fun p : Vertices×Vertices=>query p.1 p.2) J Q :=
  (Reach.magnitudes_poly.comp packed_poly).prod (Gram.row_floor_poly.comp (snd Ls Ls))

theorem decide_packed_poly : ComputableInPolyTime (fun p : Vertices×Vertices=>decidePacked p.1 p.2) J B :=
  optionGetDWithInput (decide_sums_poly.comp (query_poly.prod cap_poly)) (const false)

theorem fresh_poly : ComputableInPolyTime (fun p : Vertices×Vertices=>fresh p.1 p.2) J N :=
  binary_add' (binary_sum.comp ((map (fst N B)).comp (listAppend' (fst Ls Ls) (snd Ls Ls)))) (const 1)

theorem prepare_poly : ComputableInPolyTime (fun p : Vertices×Vertices=>prepare p.1 p.2) J Ls := by
  let r := fst Ls Ls
  let even := beq (binary_mod' ((length_list_binary L).comp r) (const 2)) (const 0)
  refine (even.ite r (cons' (fresh_poly.prod (const true)) r)).of_enc_eq ?_
  intro p
  simp [prepare]

attribute [local irreducible] prepare decidePacked in
theorem decide_joint_poly : ComputableInPolyTime (fun p : Vertices×Vertices=>decideJoint p.1 p.2) J B :=
  decide_packed_poly.comp (prepare_poly.prod (snd Ls Ls))

#print axioms packed_poly
#print axioms cap_poly
#print axioms prepare_poly
#print axioms decide_joint_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.JointReach
