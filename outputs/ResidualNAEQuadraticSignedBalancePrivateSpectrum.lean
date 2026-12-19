import ResidualNAEQuadraticSignedBalancePrivateSpectrumMath

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
open CliqueBalance.Recover.Scaled (reachSums reach_poly)
set_option maxHeartbeats 600000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev Ns := encList N
private abbrev I := encPair Ns R
private abbrev Z := encIntBin
private abbrev Q := encPair (encPair N N) (encPair N N)
private abbrev J := encPair (encPair N N) (encPair Ns N)

theorem shared_poly : ComputableInPolyTime
    (fun q : List Nat×Vertices=>shared q.1 q.2) I R :=
  filterWithInput (test:=fun (q : List Nat×Vertices) (l : Vertex)=>q.1.contains l.1)
    (snd Ns R) (contains (fst I L).fst' (snd I L).fst')

theorem private_poly : ComputableInPolyTime
    (fun q : List Nat×Vertices=>privatePart q.1 q.2) I R :=
  filterWithInput (test:=fun (q : List Nat×Vertices) (l : Vertex)=> !q.1.contains l.1)
    (snd Ns R) (bool_not.comp (contains (fst I L).fst' (snd I L).fst'))

theorem weights_poly : ComputableInPolyTime weights R Ns := Reach.magnitudes_poly.comp Gram.vector_poly

theorem sums_poly : ComputableInPolyTime sums R Ns := by
  let indices := (map unary_to_binary).comp (unary_range' (unary_add' (length_list L) (const 1)))
  have box : ComputableInPolyTime (fun r : Vertices=>List.range (r.length+1)) R Ns :=
    indices.of_enc_eq (fun _=>by simp)
  exact reach_poly.comp (box.prod weights_poly)

theorem fits_poly : ComputableInPolyTime
    (fun q : (Nat×Nat)×Nat×Nat=>fits q.1.1 q.1.2 q.2.1 q.2.2) Q B := by
  let nw := fst (encPair N N) (encPair N N)
  let cs := snd (encPair N N) (encPair N N)
  let first := intBin_sub' (intBin_mul' (const 2) (intBin_natCast.comp cs.fst')) (intBin_natCast.comp nw.fst')
  let second := intBin_sub' (intBin_mul' (const 2) (intBin_natCast.comp cs.snd')) (intBin_natCast.comp nw.snd')
  let total := intBin_add' first second
  refine (bool_and' (intBin_le' (const (-1: Int)) total) (intBin_le' total (const 1))).of_enc_eq ?_
  intro q
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [fits,abs_le,Function.comp_apply,Bool.and_eq_true,decide_eq_true_eq]

attribute [local irreducible] fits in
theorem permits_poly : ComputableInPolyTime
    (fun q : (Nat×Nat)×List Nat×Nat=>permits q.1.1 q.1.2 q.2.1 q.2.2) J B := by
  let ctx := fst J N
  have args : ComputableInPolyTime (fun p : ((Nat×Nat)×List Nat×Nat)×Nat=>
      (p.1.1,p.1.2.2,p.2)) (encPair J N) Q := ctx.fst'.prod (ctx.snd'.snd'.prod (snd J N))
  have test : ComputableInPolyTime (fun p : ((Nat×Nat)×List Nat×Nat)×Nat=>
      fits p.1.1.1 p.1.1.2 p.1.2.2 p.2) (encPair J N) B := fits_poly.comp args
  unfold permits
  exact anyWithInput (test:=fun (q : (Nat×Nat)×List Nat×Nat) s=>fits q.1.1 q.1.2 q.2.2 s)
    (snd (encPair N N) (encPair Ns N)).fst' test

private abbrev Stage := encPair R R
private abbrev Data := encPair (encPair N N) (encPair Ns Ns)

theorem mask_poly : ComputableInPolyTime
    (fun q : List Nat×Vertices=>mask q.1 q.2) I Ns := by
  let core := fst R R
  let hid := snd R R
  let ws := weights_poly.comp hid
  let range' := (map unary_to_binary).comp (unary_range' (unary_add' ((length_list L).comp core) (const 1)))
  have indices : ComputableInPolyTime (fun q : Vertices×Vertices=>List.range (q.1.length+1)) Stage Ns :=
    range'.of_enc_eq (fun _=>by simp)
  let ss := sums_poly.comp hid
  let ns := ((length_list_binary L).comp core).prod (binary_sum.comp ws)
  let data := ns.prod (ss.prod indices)
  let ctx := fst Data N
  let test := permits_poly.comp (ctx.fst'.prod (ctx.snd'.fst'.prod (snd Data N)))
  have select := filterWithInput (test:=fun (q : (Nat×Nat)×List Nat×List Nat) c=>permits q.1.1 q.1.2 q.2.1 c)
    (snd (encPair N N) (encPair Ns Ns)).snd' test
  exact select.comp (data.comp (shared_poly.prod private_poly))

#print axioms mask_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum

