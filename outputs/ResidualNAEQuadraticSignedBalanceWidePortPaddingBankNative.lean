import ResidualNAEQuadraticSignedBalanceWidePortPaddingBank

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.Padding.Bank

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev I := encPair N RS
private abbrev J := encPair R U

theorem private_count_poly : ComputableInPolyTime privateCount RS N :=
  binary_sum.comp (map (binary_sub' (length_list_binary L) (const 3)))

theorem helpers_poly : ComputableInPolyTime
    (fun q : Nat×Nat=>helpers q.1 q.2) (encPair N U) R := by
  let count := snd N U
  have indices : ComputableInPolyTime (fun q : Nat×Nat=>List.range q.2) (encPair N U) (encList N) :=
    ((map unary_to_binary).comp (unary_range' count)).of_enc_eq (fun _=>by simp)
  let base := (fst (encPair N U) N).fst'
  let idx := snd (encPair N U) N
  let entry := (binary_add' base idx).prod (const (encOut:=B) true)
  exact mapWithInput (f:=fun (q : Nat×Nat) i=>(q.1+i,true)) indices entry

theorem padded_poly : ComputableInPolyTime
    (fun q : Vertices×Nat=>padded q.1 q.2) (encPair R N) R := by
  let r := fst R N
  let base := snd R N
  let count := unary_sub' ((length_list L).comp r) (const 3)
  exact listAppend' r (helpers_poly.comp (base.prod count))

def indexed (base : Nat) (rs : Balances) : Balances :=
  rs.zipIdx.map fun p=>padded p.1 (base+privateCount (rs.take p.2))

theorem indexed_eq (base : Nat) (rs : Balances) : indexed base rs=compile base rs := by
  induction rs generalizing base with
  | nil => rfl
  | cons r rs ih =>
    rw [indexed,List.zipIdx_cons',List.map_cons,List.map_map]
    simp only [Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq,List.take_zero,privateCount,
      List.map_nil,List.sum_nil,Nat.add_zero,List.take_succ_cons,List.map_cons,List.sum_cons,←Nat.add_assoc]
    change padded r base :: indexed (base+(r.length-3)) rs = compile base (r::rs)
    rw [ih]
    rfl

theorem indexed_poly : ComputableInPolyTime
    (fun q : Nat×Balances=>indexed q.1 q.2) I RS := by
  let src := fst I J
  let idx := snd I J
  let rs := src.snd'
  let earlier := listTakeWithInput rs idx.snd'
  let start := binary_add' src.fst' (private_count_poly.comp earlier)
  exact mapWithInput (f:=fun (q : Nat×Balances) (p : Vertices×Nat)=>padded p.1 (q.1+privateCount (q.2.take p.2)))
    ((zipIdx R).comp (snd N RS)) (padded_poly.comp (idx.fst'.prod start))

theorem compile_poly : ComputableInPolyTime
    (fun q : Nat×Balances=>compile q.1 q.2) I RS :=
  indexed_poly.of_enc_eq (fun q=>congrArg RS (indexed_eq q.1 q.2).symm)

#print axioms private_count_poly
#print axioms helpers_poly
#print axioms indexed_eq
#print axioms compile_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.Padding.Bank
