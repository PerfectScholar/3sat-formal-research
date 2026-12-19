import ResidualNAEQuadraticSignedBalanceFourPortProjection

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances)
open FourPortTable (Pattern Mask)
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev F := encPair N (encPair N N)
private abbrev T := encPair N (encPair N (encPair N N))
private abbrev P := encPair B (encPair B B)
private abbrev M := encPair B (encPair B (encPair B (encPair B (encPair B (encPair B (encPair B B))))))
private abbrev RS := encBalances
private abbrev OB := encOption B
private abbrev OM := encOption M
private abbrev J := encPair T RS
private abbrev X := encPair J P
private abbrev Q4 := encPair OB (encPair OB (encPair OB OB))
private abbrev Q := encPair Q4 Q4

theorem front_poly : ComputableInPolyTime front T F := by
  let t := id' (encIn:=T)
  exact t.fst'.prod (t.snd'.fst'.prod t.snd'.snd'.fst')

theorem ports_poly : ComputableInPolyTime ports T (encList N) := by
  let t := id' (encIn:=T)
  exact cons' t.fst' (cons' t.snd'.fst' (cons' t.snd'.snd'.fst' (cons' t.snd'.snd'.snd' (const []))))

theorem valid_ports_poly : ComputableInPolyTime validPorts T B := by
  let t := id' (encIn:=T)
  let x := t.snd'.snd'.snd'
  let uvw := TripleProjection.valid_ports_poly.comp front_poly
  let ux := bool_not.comp (beq t.fst' x)
  let vx := bool_not.comp (beq t.snd'.fst' x)
  let wx := bool_not.comp (beq t.snd'.snd'.fst' x)
  exact bool_and' (bool_and' (bool_and' uvw ux) vx) wx

theorem contract_poly : ComputableInPolyTime
    (fun q : (Ports×Balances)×Pattern=>contract q.1.1 q.2 q.1.2) X RS := by
  let t := (fst J P).fst'
  let rs := (fst J P).snd'
  let p := snd J P
  let pin := (t.fst'.prod t.snd'.snd'.snd').prod p.snd'.snd'
  let first := BoundaryContract.contract_poly.comp (pin.prod rs)
  let args := ((front_poly.comp t).prod first).prod (p.fst'.prod p.snd'.fst')
  exact TripleProjection.contract_poly.comp args

theorem local_query_poly (k : Nat) : ComputableInPolyTime
    (fun q : (Ports×Balances)×Pattern=>localQuery k q.1.1 q.1.2 q.2) X OB := by
  let test := valid_ports_poly.comp (fst J P).fst'
  let solve := (TripleProjection.Search.Fixed.solve_poly k).comp ((const (encOut:=encPins) []).prod contract_poly)
  exact test.ite solve (const none)

theorem inspect_poly (k : Nat) : ComputableInPolyTime
    (fun q : Ports×Balances=>inspect k q.1 q.2) J Q := by
  let run (p : Pattern) := (local_query_poly k).comp ((id' (encIn:=J)).prod (const (encOut:=P) p))
  let half (b : Bool) := (run (b,false,false)).prod
    ((run (b,false,true)).prod ((run (b,true,false)).prod (run (b,true,true))))
  exact (half false).prod (half true)

theorem mask_poly (k : Nat) : ComputableInPolyTime
    (fun q : Ports×Balances=>mask k q.1 q.2) J OM :=
  (ComputableInPolyTime.of_finite (encIn:=Q) (encOut:=OM) resolved).comp (inspect_poly k)

#print axioms contract_poly
#print axioms local_query_poly
#print axioms mask_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection
