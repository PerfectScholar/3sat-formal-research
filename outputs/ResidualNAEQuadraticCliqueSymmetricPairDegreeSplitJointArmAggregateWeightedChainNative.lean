import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateWeightedChainEnergy

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev X := encPair Ns R
private abbrev Y := encPair X U
private abbrev J := encPair I (encPair L L)

theorem clique_chain_at_poly :
    ComputableInPolyTime (fun p : (List Nat×Clause Nat)×Nat=>cliqueChainAt p.1.1 p.1.2 p.2) Y R := by
  let input := fst X U
  let hs := input.fst'
  let r := input.snd'
  let i := snd X U
  let size := (length_list L).comp r
  let first := listGetDWithInput r (const 0) cliqueChainDefault
  let prev := (listGetDWithInput hs (unary_sub' i (const 1)) 0).prod (const (encOut:=B) false)
  let head := ite_decide (decide_eq' i (const 0)) first prev
  let mid := listGetDWithInput r (unary_add' i (const 1)) cliqueChainDefault
  let last := listGetDWithInput r (unary_add' i (const 2)) cliqueChainDefault
  let next := (listGetDWithInput hs i 0).prod (const (encOut:=B) true)
  let endRow := ite_decide (decide_eq' (unary_add' i (const 3)) size) last next
  exact cons' head (cons' mid (cons' endRow (const (encOut:=R) [])))

theorem clique_chain_rows_poly :
    ComputableInPolyTime (fun p : List Nat×Clause Nat=>cliqueChainRows p.1 p.2) X C := by
  let count := unary_sub' ((length_list L).comp (snd Ns R)) (const 2)
  exact mapWithInput (f:=fun (p : List Nat×Clause Nat) i=>cliqueChainAt p.1 p.2 i)
    (unary_range' count) clique_chain_at_poly

theorem clique_chain_pair_poly :
    ComputableInPolyTime (fun p : Int×Literal Nat×Literal Nat=>cliqueChainPair p.1 p.2.1 p.2.2) J W := by
  let w := fst I (encPair L L)
  let ls := snd I (encPair L L)
  let a := ls.fst'
  let b := ls.snd'
  let key := edge_poly.comp (a.fst'.prod b.fst')
  let weight := (beq a.snd' b.snd').ite w (intBin_neg.comp w)
  exact key.prod weight

attribute [local irreducible] cliqueChainPair

theorem clique_chain_triangle_poly :
    ComputableInPolyTime (fun p : Int×Clause Nat=>cliqueChainTriangle p.1 p.2) (encPair I R) Ws := by
  let w := fst I R
  let r := snd I R
  let read (i : Nat) := listGetDWithInput r (const (encOut:=U) i) cliqueChainDefault
  let pair (i j : Nat) := clique_chain_pair_poly.comp (w.prod ((read i).prod (read j)))
  exact cons' (pair 0 1) (cons' (pair 0 2) (cons' (pair 1 2) (const (encOut:=Ws) [])))

attribute [local irreducible] cliqueChainTriangle cliqueChainRows

theorem clique_chain_energy_rows_poly :
    ComputableInPolyTime (fun p : Int×List Nat×Clause Nat=>cliqueChainEnergyRows p.1 p.2.1 p.2.2)
      (encPair I X) Ws := by
  let Z := encPair I X
  let rows := clique_chain_rows_poly.comp (snd I X)
  let env := fst Z R
  let q := snd Z R
  have emit : ComputableInPolyTime (fun p : (Int×List Nat×Clause Nat)×Clause Nat=>
      cliqueChainTriangle p.1.1 p.2) (encPair Z R) Ws :=
    clique_chain_triangle_poly.comp (env.fst'.prod q)
  exact flatMapWithInput (f:=fun (p : Int×List Nat×Clause Nat) q=>cliqueChainTriangle p.1 q) rows emit

#print axioms clique_chain_rows_poly
#print axioms clique_chain_triangle_poly
#print axioms clique_chain_energy_rows_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

