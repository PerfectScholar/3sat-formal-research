import ResidualNAEQuadraticSignedBalanceFourPortAggregate

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Aggregate

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
open FourPortTable (Mask)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev T := encPair N (encPair N (encPair N N))
private abbrev M := encPair B (encPair B (encPair B (encPair B (encPair B (encPair B (encPair B B))))))
private abbrev OM := encOption M
private abbrev Ms := encList M
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev PS := encList RS
private abbrev J := encPair T RS
private abbrev RR := encPair RS OM
private abbrev RRList := encList RR
private abbrev Ns := encList N
private abbrev O := encOption RS

theorem reports_poly (k : Nat) : ComputableInPolyTime
    (fun q : Ports×Balances=>reports k q.1 q.2) J RRList := by
  let split := BoundaryDiscover.split_poly.comp ((ports_poly.comp (fst T RS)).prod (snd T RS))
  let piece := snd J RS
  let read := (mask_poly k).comp ((fst J RS).fst'.prod piece)
  exact mapWithInput (f:=fun (q : Ports×Balances) p=>(p,mask k q.1 p)) split (piece.prod read)

theorem meet_poly : ComputableInPolyTime (fun q : Mask×Mask=>meet q.1 q.2) (encPair M M) M :=
  ComputableInPolyTime.of_finite _

theorem fold_poly : ComputableInPolyTime (fun ms : List Mask=>ms.foldl meet full) Ms M := by
  let ctx := fst (encPair Ms M) M
  let step := meet_poly.comp (ctx.snd'.prod (snd (encPair Ms M) M))
  have growth : PolyBounded (fun ms : List Mask=>(Ms ms).length) (fun _=>(M full).length) :=
    PolyBounded.const _
  exact foldlWith_of_bounded_growth (step:=fun (_ : List Mask) a b=>meet a b) id' id'
    (const full) step growth (fun _ _ _ _=>by simp [M,encBool_apply])

theorem combined_poly : ComputableInPolyTime combined RRList M := by
  let each := optionGetDWithInput (snd RS OM) (const (encOut:=M) full)
  exact fold_poly.comp (map each)

theorem kept_poly : ComputableInPolyTime kept RRList PS := by
  have test : ComputableInPolyTime (fun q : Report=>q.2.isNone) RR B := by
    refine (bool_not.comp (optionIsSome (snd RS OM))).of_enc_eq ?_
    intro q
    cases h : q.2 <;> simp [h,Function.comp_apply]
  let keep := filter test
  exact (map (fst RS OM)).comp keep

theorem support_poly : ComputableInPolyTime BoundaryAgreement.support RS Ns := by
  let names := map (fst N B)
  exact flatMapWithInput (f:=fun (_ : Balances) r=>r.map Prod.fst) id'
    (names.comp (snd RS R))

theorem max_list_poly : ComputableInPolyTime (fun xs : List Nat=>xs.foldl max 0) Ns N := by
  let old := (fst (encPair Ns N) N).snd'
  let next := snd (encPair Ns N) N
  exact foldlWith_of_bounded_growth (step:=fun (_ : List Nat) a b=>max a b) id' id'
    (const 0) (binary_max' old next) PolyBounded.self (fun xs acc x xm=>by
      have h := length_le_encList_of_mem N xm
      change (N x).length≤(Ns xs).length at h
      rcases le_total acc x with le|le
      · rw [max_eq_right le]
        omega
      · rw [max_eq_left le]
        omega)

theorem base_poly : ComputableInPolyTime
    (fun q : Ports×Balances=>base q.1 q.2) J N := by
  let names := listAppend' (ports_poly.comp (fst T RS)) (support_poly.comp (snd T RS))
  exact binary_add' (max_list_poly.comp names) (const 1)

theorem live_poly : ComputableInPolyTime live M B := ComputableInPolyTime.of_finite _

private abbrev Input := encPair J RRList
private abbrev Stage := encPair Input M

theorem finish_poly : ComputableInPolyTime
    (fun q : ((Ports×Balances)×List Report)×Mask=>
      if live q.2 then some (Transfer.emit q.1.1.1 (base q.1.1.1 q.1.1.2) q.2++(kept q.1.2).flatten)
      else none) Stage O := by
  let ctx := fst Input M
  let src := ctx.fst'
  let rep := ctx.snd'
  let m := snd Input M
  let start := base_poly.comp src
  let emitted := Transfer.emit_poly.comp ((src.fst'.prod start).prod m)
  let retained := BoundaryProjection.flatten_poly.comp (kept_poly.comp rep)
  exact (live_poly.comp m).ite ((optionSome RS).comp (listAppend' emitted retained)) (const none)

theorem rewrite_at_poly (k : Nat) : ComputableInPolyTime
    (fun q : Ports×Balances=>rewriteAt k q.1 q.2) J O := by
  let stage := (id' (encIn:=J)).prod (reports_poly k)
  let payload := (id' (encIn:=Input)).prod (combined_poly.comp (snd J RRList))
  exact (finish_poly.comp payload).comp stage

#print axioms reports_poly
#print axioms combined_poly
#print axioms base_poly
#print axioms rewrite_at_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Aggregate
