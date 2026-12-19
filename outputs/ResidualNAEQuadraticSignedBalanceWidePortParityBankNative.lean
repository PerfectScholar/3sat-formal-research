import ResidualNAEQuadraticSignedBalanceWidePortParityBank

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.Bank

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
open CanonicalResidual.PhaseJoin.AffineRows (encEqn)
open FourPortProjection.Aggregate (support_poly max_list_poly)
set_option maxHeartbeats 2700000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev C := encPair R B
private abbrev Cs := encList C
private abbrev G := XORSAT.encoding
private abbrev I := encPair N Cs
private abbrev J := encPair C U
private abbrev O := encOption B

theorem equation_poly : ComputableInPolyTime equation C encEqn := by
  let r := fst R B
  let sign := snd R B
  let neg := (length_list_binary L).comp ((filter (bool_not.comp (snd N B))).comp r)
  let rhs := bool_xor.comp (sign.prod (AffineProjection.odd_poly.comp neg))
  refine (encAffineEquation_mk_polyTime N ((map (fst N B)).comp r) rhs).of_enc_eq ?_
  intro p
  change encEqn ⟨p.1.map Prod.fst,p.2 ^^ AffineProjection.odd (p.1.countP fun l=> !l.2)⟩=_
  rw [List.countP_eq_length_filter]
  rfl

theorem system_poly : ComputableInPolyTime system Cs G := map equation_poly

theorem need_poly : ComputableInPolyTime need C N := by
  let half := binary_div' ((length_list_binary L).comp (fst R B)) (const 2)
  exact binary_sub' half ((snd R B).ite (const 1) (const 0))

def offset (ps : Cores) : Nat := (ps.map need).sum

theorem offset_poly : ComputableInPolyTime offset Cs N :=
  binary_sum.comp (map need_poly)

def indexed (base : Nat) (ps : Cores) : Balances :=
  ps.zipIdx.map fun q=>row q.1.1 (base+offset (ps.take q.2)) q.1.2

theorem indexed_eq (base : Nat) (ps : Cores) : indexed base ps=compile base ps := by
  induction ps generalizing base with
  | nil => rfl
  | cons p ps ih =>
    rw [indexed,List.zipIdx_cons',List.map_cons,List.map_map]
    simp only [Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq,List.take_zero,offset,
      List.map_nil,List.sum_nil,Nat.add_zero,List.take_succ_cons,List.map_cons,List.sum_cons,←Nat.add_assoc]
    change row p.1 base p.2::indexed (base+need p) ps=compile base (p::ps)
    rw [ih]
    rfl

theorem compile_poly : ComputableInPolyTime (fun q : Nat×Cores=>compile q.1 q.2) I RS := by
  let src := fst I J
  let entry := snd I J
  let pre := listTakeWithInput src.snd' entry.snd'
  let base := binary_add' src.fst' (offset_poly.comp pre)
  let emit := ParityRow.row_poly.comp (entry.fst'.fst'.prod (base.prod entry.fst'.snd'))
  refine (mapWithInput (f:=fun (q : Nat×Cores) (p : Core×Nat)=>row p.1.1 (q.1+offset (q.2.take p.2)) p.1.2)
    ((zipIdx C).comp (snd N Cs)) emit).of_enc_eq ?_
  intro q
  exact congrArg RS (indexed_eq q.1 q.2).symm

theorem decode_row_poly : ComputableInPolyTime decodeRow R C := by
  let half := unary_div' (length_list L) (const 2)
  let parity := unary_mod' half (const 2)
  let len := unary_add' half parity
  exact (listTakeWithInput id' len).prod (AffineProjection.odd_poly.comp (unary_to_binary.comp half))

theorem decode_poly : ComputableInPolyTime decode RS Cs := map decode_row_poly

theorem valid_check_poly : ComputableInPolyTime
    (fun q : Nat×Cores=>validCheck q.1 q.2) I B := by
  let ctx := fst (encPair I C) L
  let l := snd (encPair I C) L
  let names := allWithInput (test:=fun (q : (Nat×Cores)×Core) (l : Vertex)=>decide (l.1<q.1.1))
    (snd I C).fst' (binary_lt' l.fst' ctx.fst'.fst')
  let size := (length_list_binary L).comp (snd I C).fst'
  let wide := binary_le' (const 2) size
  let even := beq (binary_mod' size (const 2)) (const 0)
  exact allWithInput (test:=fun (q : Nat×Cores) (p : Core)=>
    decide (2≤p.1.length) && decide (p.1.length%2=0) && p.1.all (fun l=>decide (l.1<q.1)))
    (snd N Cs) (bool_and' (bool_and' wide even) names)

theorem floor_poly : ComputableInPolyTime floor Cs N :=
  binary_add' (max_list_poly.comp (support_poly.comp (map (fst R B)))) (const 1)

theorem candidates_poly : ComputableInPolyTime candidates RS (encList N) :=
  cons' (floor_poly.comp decode_poly) ((AutarkyProfile.dedup_poly N).comp support_poly)

theorem check_at_poly : ComputableInPolyTime
    (fun q : Balances×Nat=>checkAt q.1 q.2) (encPair RS N) B := by
  let rs := fst RS N
  let input := (snd RS N).prod (decode_poly.comp rs)
  exact bool_and' (valid_check_poly.comp input) (beq (compile_poly.comp input) rs)

theorem recognized_poly : ComputableInPolyTime recognized RS B :=
  anyWithInput (test:=checkAt) candidates_poly check_at_poly

theorem solve_poly : ComputableInPolyTime solve RS O := by
  let decide := XORSAT.computableInPolyTime_solve.comp (system_poly.comp decode_poly)
  exact recognized_poly.ite ((optionSome B).comp decide) (const none)

#print axioms compile_poly
#print axioms decode_poly
#print axioms recognized_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.Bank
