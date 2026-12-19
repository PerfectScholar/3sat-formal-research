import ResidualNAEQuadraticSignedBalanceBoundaryProjection

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encVertices
private abbrev RS := encBalances
private abbrev P := encList RS
private abbrev K := encKey
private abbrev J := encPair K RS
private abbrev X := encPair J B
private abbrev S := Feedback.encState
private abbrev O := encOption RS
private abbrev Os := encList O
private abbrev OBool := encOption B

theorem local_query_poly (k : Nat) : ComputableInPolyTime
    (fun q : (Key×Balances)×Bool=>localQuery k q.1.1 q.1.2 q.2) X OBool := by
  let key := (fst J B).fst'
  let bank := (fst J B).snd'
  let pin := key.prod (snd J B)
  let original := (Articulation.Closure.solve_poly k).comp ((const (encOut:=encPins) []).prod bank)
  let reduced := BoundaryContract.contract_poly.comp (pin.prod bank)
  let compressed := (Articulation.Closure.solve_poly k).comp ((const (encOut:=encPins) []).prod reduced)
  refine ((beq key.fst' key.snd').ite
    ((snd J B).ite (const (encOut:=OBool) (some false)) original) compressed).of_enc_eq ?_
  intro q
  by_cases h : q.1.1.1=q.1.1.2 <;> simp [localQuery,h,Function.comp_apply]
/- Native second query retains the answer to the first. -/
attribute [local irreducible] localQuery in
theorem other_phase_poly (k : Nat) : ComputableInPolyTime (fun q : (Key×Balances)×Bool=>
    match localQuery k q.1.1 q.1.2 true with
    | none => some q.1.2
    | some other =>
      if q.2 then if other then some [] else some [ModFour.pinRow (q.1.1,false)]
      else if other then some [ModFour.pinRow (q.1.1,true)] else none) X O := by
  let key := (fst J B).fst'
  let check := (local_query_poly k).comp ((fst J B).prod (const true))
  let fallback := (optionSome RS).comp (fst J B).snd'
  let Y := encPair X B
  let p := key.comp (fst X B)
  let same := (fst X B).snd'
  let other := snd X B
  let equalRow := ModFour.pin_row_poly.comp (p.prod (const false))
  let oppositeRow := ModFour.pin_row_poly.comp (p.prod (const (encOut:=B) true))
  let equal := (optionSome RS).comp (cons' equalRow (const []))
  let opposite := (optionSome RS).comp (cons' oppositeRow (const []))
  let resolved := same.ite (other.ite (const (encOut:=O) (some [])) equal)
    (other.ite opposite (const none))
  refine (optionElimWithInput (body:=fun (q : (Key×Balances)×Bool) other=>
    if q.2 then if other then some [] else some [ModFour.pinRow (q.1.1,false)]
    else if other then some [ModFour.pinRow (q.1.1,true)] else none)
    check fallback resolved).of_enc_eq ?_
  intro q
  cases h : localQuery k q.1.1 q.1.2 true <;> simp [h,Function.comp_apply]

attribute [local irreducible] localQuery in
theorem summarize_poly (k : Nat) : ComputableInPolyTime
    (fun q : Key×Balances=>summarize k q.1 q.2) J O := by
  let first := (local_query_poly k).comp ((id' (encIn:=J)).prod (const false))
  let fallback := (optionSome RS).comp (snd K RS)
  refine (optionElimWithInput (body:=fun (q : Key×Balances) same=>
    match localQuery k q.1 q.2 true with
    | none => some q.2
    | some other =>
      if same then if other then some [] else some [ModFour.pinRow (q.1,false)]
      else if other then some [ModFour.pinRow (q.1,true)] else none)
    first fallback (other_phase_poly k)).of_enc_eq ?_
  intro q
  cases h : localQuery k q.1 q.2 false with
  | none => simp [summarize,h,Function.comp_apply]
  | some b =>
    simp only [summarize,Function.comp_apply,h,Option.elim_some]
    cases localQuery k q.1 q.2 true <;> rfl

attribute [local irreducible] summarize in
theorem reports_poly (k : Nat) : ComputableInPolyTime
    (fun q : Key×List Balances=>reports k q.1 q.2) (encPair K P) Os :=
  mapWithInput (f:=fun (q : Key×List Balances) r=>summarize k q.1 r) (snd K P)
    ((summarize_poly k).comp ((fst (encPair K P) RS).fst'.prod (snd (encPair K P) RS)))

theorem rewritten_poly (k : Nat) : ComputableInPolyTime
    (fun q : Key×List Balances=>rewritten k q.1 q.2) (encPair K P) (encOption P) := by
  let all := allWithInput (test:=fun (_ : List (Option Balances)) a=>a.isSome)
    (id' (encIn:=Os)) (optionIsSome (snd Os O))
  let gather := map (optionGetDWithInput (id' (encIn:=O)) (const (encOut:=RS) []))
  exact (all.ite ((optionSome P).comp gather) (const none)).comp (reports_poly k)

theorem flatten_poly : ComputableInPolyTime (fun ps : List Balances=>ps.flatten) P RS :=
  (flatMapWithInput (f:=fun (_ : List Balances) p=>p) id' (snd P RS)).of_enc_eq
    (fun _=>by rw [List.flatten_eq_flatMap]; rfl)

theorem rewrite_at_poly (k : Nat) : ComputableInPolyTime
    (fun q : Key×Balances=>rewriteAt k q.1 q.2) J O := by
  let key := fst K RS
  let ports := cons' key.fst' (cons' key.snd' (const (encOut:=encList N) []))
  let split := BoundaryDiscover.split_poly.comp (ports.prod (snd K RS))
  let rewrite := (rewritten_poly k).comp (key.prod split)
  exact optionMapWithInput (f:=fun (_ : Key×Balances) ps=>ps.flatten) rewrite
    (flatten_poly.comp (snd J P))

#print axioms local_query_poly
#print axioms summarize_poly
#print axioms rewritten_poly
#print axioms rewrite_at_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryProjection
