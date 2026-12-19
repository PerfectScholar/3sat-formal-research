import ResidualNAEQuadraticSignedBalanceWidePortPrivatePairExtract
import ResidualPhaseAffineProjectionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.PrivatePairs.Extract

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
open CanonicalResidual.PhaseJoin.AffineRows (encEqn labels_poly)
open CanonicalResidual.ProjectionWidth
open FourPortProjection.Aggregate (support_poly)
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev G := XORSAT.encoding
private abbrev S := encPair G RS
private abbrev P := encPair R R
private abbrev OP := encOption P
private abbrev I := encPair Ns R
private abbrev J := encPair I P
private abbrev A := encPair S R
private abbrev RR := encPair R OP
private abbrev RRs := encList RR

theorem names_poly : ComputableInPolyTime names R Ns := map (fst N B)

theorem eligible_poly : ComputableInPolyTime
    (fun q : (List Nat×Vertices)×Vertex=>eligible q.1.1 q.1.2 q.2) (encPair I L) B := by
  let ctx := fst I L
  let l := snd I L
  let r := ctx.snd'
  let name := l.fst'
  let off := bool_not.comp (contains ctx.fst' name)
  let twice := beq (countWithInput r l) (const 2)
  let pair := beq (countWithInput (names_poly.comp r) name) (const 2)
  exact bool_and' (bool_and' off twice) pair

theorem candidate_poly : ComputableInPolyTime
    (fun q : List Nat×Vertices=>candidate q.1 q.2) I P := by
  let keep := filterWithInput (test:=fun (q : List Nat×Vertices) l=> !eligible q.1 q.2 l)
    (snd Ns R) (bool_not.comp eligible_poly)
  let hidden := filterWithInput (test:=fun (q : List Nat×Vertices) l=>eligible q.1 q.2 l)
    (snd Ns R) eligible_poly
  exact keep.prod ((AutarkyProfile.dedup_poly L).comp hidden)

private theorem not_contains_poly : ComputableInPolyTime
    (fun q : List Nat×Nat=>decide (q.2∉q.1)) (encPair Ns N) B := by
  refine (bool_not.comp (contains (fst Ns N) (snd Ns N))).of_enc_eq ?_
  intro q
  by_cases h : q.2∈q.1 <;> simp [h]

theorem check_poly : ComputableInPolyTime
    (fun q : (List Nat×Vertices)×Split=>check q.1.1 q.1.2 q.2) J B := by
  let ctx := fst I P
  let p := snd I P
  let c := p.fst'
  let h := p.snd'
  let hs := names_poly.comp h
  let joined := listAppend' c (listAppend' h h)
  have perm : ComputableInPolyTime (fun q : (List Nat×Vertices)×Split=>
      RelayReorder.sameRow q.1.2 (q.2.1++q.2.2++q.2.2)) J B :=
    (RelayReorder.sameRow_poly.comp (ctx.snd'.prod joined)).of_enc_eq (fun _=>by rw [List.append_assoc]; rfl)
  let nd := beq ((AutarkyProfile.dedup_poly N).comp hs) hs
  let apart := allWithInput (test:=fun (q : (List Nat×Vertices)×Split) (l : Vertex)=>decide (l.1∉names q.2.2)) c
    (not_contains_poly.comp ((hs.comp (fst J L)).prod (snd J L).fst'))
  let quiet := allWithInput (test:=fun (q : (List Nat×Vertices)×Split) (x : Nat)=>decide (x∉q.1.1)) hs
    (not_contains_poly.comp ((fst J N).fst'.fst'.prod (snd J N)))
  let len := (length_list_binary L).comp c
  let even := beq (binary_mod' len (const 2)) (const 0)
  let enough := binary_le' (binary_div' len (const 2)) (binary_add' ((length_list_binary L).comp h) (const 1))
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' perm nd) apart) quiet) even) enough

theorem detect_poly : ComputableInPolyTime
    (fun q : List Nat×Vertices=>detect q.1 q.2) I OP := by
  let both := (id' (encIn:=I)).prod candidate_poly
  let finish := check_poly.ite ((optionSome P).comp (snd I P)) (const none)
  exact finish.comp both

theorem exterior_poly : ComputableInPolyTime
    (fun q : State×Vertices=>exterior q.1 q.2) A Ns := by
  let filterOther := filterWithInput (test:=fun (q : State×Vertices) r=>r != q.2) (fst S R).snd'
    (bool_not.comp (beq (snd A R) (fst A R).snd'))
  let labels := labels_poly.comp (fst S R).fst'
  exact listAppend' labels (support_poly.comp filterOther)

theorem inspect_poly : ComputableInPolyTime
    (fun q : State×Vertices=>inspect q.1 q.2) A OP :=
  detect_poly.comp (exterior_poly.prod (snd S R))

theorem reports_poly : ComputableInPolyTime reports S RRs :=
  mapWithInput (f:=fun (s : State) r=>(r,inspect s r)) (snd G RS) ((snd S R).prod inspect_poly)

theorem equation_poly : ComputableInPolyTime
    (fun q : Split=>equation q.1 q.2) P encEqn := by
  let c := fst R R
  let h := snd R R
  let k := binary_add' (binary_div' ((length_list_binary L).comp c) (const 2)) ((length_list_binary L).comp h)
  exact Bank.equation_poly.comp (c.prod (AffineProjection.odd_poly.comp k))

theorem known_poly : ComputableInPolyTime known RRs G := by
  let keep := filter (optionIsSome (snd R OP))
  let val := optionGetDWithInput (snd R OP) (const (encOut:=P) ([],[]))
  exact (map (equation_poly.comp val)).comp keep

theorem kept_poly : ComputableInPolyTime kept RRs RS := by
  have test : ComputableInPolyTime (fun q : Report=>q.2.isNone) RR B := by
    refine (bool_not.comp (optionIsSome (snd R OP))).of_enc_eq ?_
    intro q
    cases h : q.2 <;> simp [h,Function.comp_apply]
  exact (map (fst R OP)).comp (filter test)

theorem reduce_poly : ComputableInPolyTime reduce S S := by
  let stage := (id' (encIn:=S)).prod reports_poly
  let rep := snd S RRs
  let result := (listAppend' (fst S RRs).fst' (known_poly.comp rep)).prod (kept_poly.comp rep)
  exact result.comp stage

#print axioms candidate_poly
#print axioms detect_poly
#print axioms reports_poly
#print axioms reduce_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.PrivatePairs.Extract
