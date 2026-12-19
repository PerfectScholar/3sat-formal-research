import ResidualNAEQuadraticSignedBalanceTripleProjection
import ResidualNAEQuadraticSignedBalanceBoundaryProjectionClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
open TripleTable (Ports Pattern Mask)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev T := encPair N (encPair N N)
private abbrev P := encPair B B
private abbrev M := encPair B (encPair B (encPair B B))
private abbrev RS := encBalances
private abbrev R := encVertices
private abbrev O := encOption RS
private abbrev OB := encOption B
private abbrev OM := encOption M
private abbrev J := encPair T RS
private abbrev X := encPair J P
private abbrev Q := encPair OB (encPair OB (encPair OB OB))

theorem ports_poly : ComputableInPolyTime ports T (encList N) := by
  let t := id' (encIn:=T)
  exact cons' t.fst' (cons' t.snd'.fst' (cons' t.snd'.snd' (const [])))

theorem valid_ports_poly : ComputableInPolyTime validPorts T B := by
  let t := id' (encIn:=T)
  let uv := bool_not.comp (beq t.fst' t.snd'.fst')
  let uw := bool_not.comp (beq t.fst' t.snd'.snd')
  let vw := bool_not.comp (beq t.snd'.fst' t.snd'.snd')
  exact bool_and' (bool_and' uv uw) vw

theorem contract_poly : ComputableInPolyTime
    (fun q : (Ports×Balances)×Pattern=>contract q.1.1 q.2 q.1.2) X RS := by
  let t := (fst J P).fst'
  let rs := (fst J P).snd'
  let p := snd J P
  let firstPin := (t.fst'.prod t.snd'.fst').prod p.fst'
  let secondPin := (t.fst'.prod t.snd'.snd').prod p.snd'
  let first := BoundaryContract.contract_poly.comp (firstPin.prod rs)
  exact BoundaryContract.contract_poly.comp (secondPin.prod first)

theorem local_query_poly (k : Nat) : ComputableInPolyTime
    (fun q : (Ports×Balances)×Pattern=>localQuery k q.1.1 q.1.2 q.2) X OB := by
  let test := valid_ports_poly.comp (fst J P).fst'
  let solve := (BoundaryProjection.Closure.solve_poly k).comp ((const (encOut:=encPins) []).prod contract_poly)
  exact test.ite solve (const none)

theorem inspect_poly (k : Nat) : ComputableInPolyTime
    (fun q : Ports×Balances=>inspect k q.1 q.2) J Q := by
  let run (p : Pattern) := (local_query_poly k).comp ((id' (encIn:=J)).prod (const (encOut:=P) p))
  exact (run (false,false)).prod ((run (false,true)).prod ((run (true,false)).prod (run (true,true))))

theorem mask_poly (k : Nat) : ComputableInPolyTime
    (fun q : Ports×Balances=>mask k q.1 q.2) J OM :=
  (ComputableInPolyTime.of_finite (encIn:=Q) (encOut:=OM) resolved).comp (inspect_poly k)

attribute [local irreducible] mask TripleTable.emit in
theorem summarize_poly (k : Nat) : ComputableInPolyTime
    (fun q : Ports×Balances=>summarize k q.1 q.2) J O := by
  let fallback := (optionSome RS).comp (snd T RS)
  let emit := TripleTable.emit_poly.comp ((fst J M).fst'.prod (snd J M))
  let src := fst (encPair J M) RS
  let out := snd (encPair J M) RS
  let original := src.fst'.snd'
  let enough := binary_le' ((length_list_binary R).comp out) ((length_list_binary R).comp original)
  let choose := enough.ite ((optionSome RS).comp out) ((optionSome RS).comp original)
  have branch : ComputableInPolyTime (fun q : ((Ports×Balances)×Mask)×Balances=>
    if q.2.length≤q.1.1.2.length then some q.2 else some q.1.1.2) (encPair (encPair J M) RS) O := by
    refine choose.of_enc_eq ?_
    intro q
    by_cases h : q.2.length≤q.1.1.2.length <;> simp [h,Function.comp_apply]
  let second := optionElimWithInput (body:=fun (q : (Ports×Balances)×Mask) out=>
    if out.length≤q.1.2.length then some out else some q.1.2) emit (const (encOut:=O) none) branch
  refine (optionElimWithInput (body:=fun (q : Ports×Balances) m=>
    match TripleTable.emit q.1 m with
    | none => none
    | some out => if out.length≤q.2.length then some out else some q.2)
    (mask_poly k) fallback (second.of_enc_eq ?_)).of_enc_eq ?_
  · intro q
    cases h : TripleTable.emit q.1.1 q.2 <;> simp [h,Function.comp_apply]
  · intro q
    cases h : mask k q.1 q.2 <;> simp [summarize,h,Function.comp_apply]; rfl

theorem rewrite_at_poly (k : Nat) : ComputableInPolyTime
    (fun q : Ports×Balances=>rewriteAt k q.1 q.2) J O := by
  let t := fst T RS
  let split := BoundaryDiscover.split_poly.comp ((ports_poly.comp t).prod (snd T RS))
  let rewrite := (BoundaryRewrite.rewrite_reports_poly T (summarize k) (summarize_poly k)).comp (t.prod split)
  exact optionMapWithInput (f:=fun (_ : Ports×Balances) ps=>ps.flatten) rewrite
    (BoundaryProjection.flatten_poly.comp (snd J (encList RS)))

#print axioms contract_poly
#print axioms local_query_poly
#print axioms mask_poly
#print axioms summarize_poly
#print axioms rewrite_at_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleProjection
