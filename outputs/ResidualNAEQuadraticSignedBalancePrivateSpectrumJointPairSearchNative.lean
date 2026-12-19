import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointPairSearch

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointPair.Search

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Direction (TallyRow TallyRows TallyState encTallyRow encTallyRows encTallyState)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open TallyBank.Closure (rank)
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev U := encUnary
private abbrev B := encBool
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev S := encTallyState
private abbrev G := XORSAT.encoding
private abbrev K := encPair T (encPair T N)
private abbrev P := K
private abbrev Ps := encList P
private abbrev SP := encPair S P
private abbrev Q := encPair U S
private abbrev Query := encPair Q P
private abbrev O := encOption S

theorem interface_poly : ComputableInPolyTime (fun q : TallyState×Ticket=>interface q.1 q.2) SP Ns := by
  let t := snd S P
  let pair := t.fst'.prod t.snd'.fst'
  exact Bundle.Pair.exterior_poly.comp ((fst S P).prod pair)

theorem tickets_poly : ComputableInPolyTime tickets S Ps := by
  let A := encPair S T
  let src := fst A T
  let pair := src.snd'.prod ((snd A T).prod (const (encOut:=N) 0))
  let inner := mapWithInput (f:=fun (q : TallyState×TallyRow) r=>(q.2,r,0)) (fst S T).snd' pair
  exact flatMapWithInput (f:=fun (s : TallyState) r=>s.2.map fun q=>(r,q,0)) (snd G Ts) inner

attribute [local irreducible] JointPair.reduce Bundle.Pair.install in
theorem trial_poly : ComputableInPolyTime (fun q : (Nat×TallyState)×Ticket=>trial q.1.1 q.1.2 q.2) Query O := by
  let src := fst Q P
  let ticket := snd Q P
  let ctx := src.snd'.prod ticket
  let external := interface_poly.comp (src.snd'.prod (snd Q P))
  let result := JointPair.reduce_poly.comp (src.fst'.prod (external.prod (ticket.fst'.prod ticket.snd'.fst')))
  let a := fst Query T
  let installed := Bundle.Pair.install_poly.comp ((ctx.comp a).prod (snd Query T))
  let old := TallyBank.Closure.rank_poly.comp ((src.comp a).snd'.snd')
  let new := TallyBank.Closure.rank_poly.comp installed.snd'
  have body : ComputableInPolyTime (fun z : ((Nat×TallyState)×Ticket)×TallyRow=>
      let out := Bundle.Pair.install z.1.1.2 z.1.2 z.2
      if rank out.2<rank z.1.1.2.2 then some out else none) (encPair Query T) O :=
    ((unary_lt' new old).ite ((optionSome S).comp installed) (const none)).of_enc_eq (fun _=>by simp [Function.comp_apply])
  let finish := optionElimWithInput (body:=fun (z : (Nat×TallyState)×Ticket) r=>
      let out := Bundle.Pair.install z.1.2 z.2 r
      if rank out.2<rank z.1.2.2 then some out else none) result (const none) body
  exact ((Bundle.Pair.legal_poly.comp ctx).ite finish (const none)).of_enc_eq (fun z=>by
    cases h : JointPair.reduce z.1.1 (interface z.1.2 z.2) z.2.1 z.2.2.1 <;> simp [trial,h,Function.comp_apply])

theorem choose_poly : ComputableInPolyTime (fun q : Nat×TallyState=>choose q.1 q.2) Q O :=
  findSome_poly (offer:=fun (q : Nat×TallyState) t=>trial q.1 q.2 t) (tickets_poly.comp (snd U S)) trial_poly

#print axioms interface_poly
#print axioms tickets_poly
#print axioms trial_poly
#print axioms choose_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointPair.Search
