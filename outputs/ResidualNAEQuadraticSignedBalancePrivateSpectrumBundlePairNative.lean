import ResidualNAEQuadraticSignedBalancePrivateSpectrumBundlePair
import ResidualNAEQuadraticSignedBalancePrivateSpectrumBundleNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Bundle.Pair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector Weight)
open Direction (TallyRow TallyRows TallyState encVector encTallyRow encTallyRows encTallyState)
open TallyBank.Closure (rank)
open CanonicalResidual.PhaseJoin.AffineRows (labels_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev W := encPair N I
private abbrev V := encVector
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev S := encTallyState
private abbrev G := XORSAT.encoding
private abbrev P := encPair T T
private abbrev ST := encPair S P
private abbrev K := encPair T (encPair T N)
private abbrev Ks := encList K
private abbrev SK := encPair S K
private abbrev Q := encPair U S
private abbrev Query := encPair Q K
private abbrev O := encOption S
private abbrev C := encPair T (encPair T (encPair N N))

theorem names_of_poly : ComputableInPolyTime namesOf T Ns := TallyProject.names_poly.comp (fst V Is)

theorem rest_poly : ComputableInPolyTime (fun q : TallyState×TallyRow×TallyRow=>rest q.1 q.2.1 q.2.2) ST Ts := by
  let src := fst ST T
  let r := snd ST T
  let test := bool_and' (bool_not.comp (beq r src.snd'.fst')) (bool_not.comp (beq r src.snd'.snd'))
  exact filterWithInput (test:=fun (q : TallyState×TallyRow×TallyRow) r=>r != q.2.1 && r != q.2.2) (fst S P).snd' test

theorem exterior_poly : ComputableInPolyTime (fun q : TallyState×TallyRow×TallyRow=>exterior q.1 q.2.1 q.2.2) ST Ns := by
  let names := (flatten N).comp ((map names_of_poly).comp rest_poly)
  exact (listAppend' (labels_poly.comp (fst S P).fst') names).of_enc_eq (fun _=>by simp [exterior,List.flatMap_def,Function.comp_apply])

theorem pair_names_poly : ComputableInPolyTime (fun q : TallyRow×TallyRow=>pairNames q.1 q.2) P Ns :=
  (AutarkyProfile.dedup_poly N).comp (listAppend' (names_of_poly.comp (fst T T)) (names_of_poly.comp (snd T T)))

theorem coefficient_poly : ComputableInPolyTime (fun q : TallyRow×Nat=>coefficient q.1 q.2) (encPair T N) I := by
  let X := encPair T N
  let r := (fst T N).fst'
  let selected := filterWithInput (test:=fun (q : TallyRow×Nat) p=>p.1==q.2) r (beq (snd X W).fst' (fst X W).snd')
  exact intBin_sum.comp ((map (snd N I)).comp selected)

theorem same_column_poly : ComputableInPolyTime (fun q : TallyRow×TallyRow×Nat×Nat=>sameColumn q.1 q.2.1 q.2.2.1 q.2.2.2) C B := by
  let r := fst T (encPair T (encPair N N))
  let t := (snd T (encPair T (encPair N N))).fst'
  let x := (snd T (encPair T (encPair N N))).snd'.fst'
  let y := (snd T (encPair T (encPair N N))).snd'.snd'
  let a := coefficient_poly.comp (r.prod x)
  let b := coefficient_poly.comp (t.prod y)
  let c := coefficient_poly.comp (t.prod x)
  let d := coefficient_poly.comp (r.prod y)
  exact beq (intBin_mul' a b) (intBin_mul' c d)

theorem hidden_group_poly : ComputableInPolyTime (fun q : TallyState×Ticket=>hiddenGroup q.1 q.2) SK Ns := by
  let t := snd S K
  let pair := t.fst'.prod t.snd'.fst'
  let ext := exterior_poly.comp ((fst S K).prod pair)
  let candidates := pair_names_poly.comp pair
  let src := fst SK N
  let y := snd SK N
  let owner := src.snd'
  let same := same_column_poly.comp (owner.fst'.prod (owner.snd'.fst'.prod (owner.snd'.snd'.prod y)))
  let privateName := bool_not.comp (contains (ext.comp src) y)
  exact filterWithInput (test:=fun (q : TallyState×Ticket) y=> !(exterior q.1 q.2.1 q.2.2.1).contains y && sameColumn q.2.1 q.2.2.1 q.2.2.2 y)
    candidates (bool_and' privateName same)

theorem interface_poly : ComputableInPolyTime (fun q : TallyState×Ticket=>interface q.1 q.2) SK Ns := by
  let t := snd S K
  let pair := t.fst'.prod t.snd'.fst'
  let ext := exterior_poly.comp ((fst S K).prod pair)
  let kept := filterWithInput (test:=fun (q : TallyState×Ticket) y=> !(hiddenGroup q.1 q.2).contains y)
    (pair_names_poly.comp pair) (bool_not.comp (contains (hidden_group_poly.comp (fst SK N)) (snd SK N)))
  exact listAppend' ext kept

theorem pair_tickets_poly : ComputableInPolyTime (fun q : TallyRow×TallyRow=>(pairNames q.1 q.2).map fun x=>(q.1,q.2,x)) P Ks := by
  let src := fst P N
  exact mapWithInput (f:=fun (q : TallyRow×TallyRow) x=>(q.1,q.2,x)) pair_names_poly
    (src.fst'.prod (src.snd'.prod (snd P N)))

theorem tickets_poly : ComputableInPolyTime tickets S Ks := by
  let A := encPair Ts T
  let r := (fst A T).snd'
  let onePair := pair_tickets_poly.comp (r.prod (snd A T))
  let oneRow := (flatten K).comp (mapWithInput (f:=fun (q : TallyRows×TallyRow) t=>(pairNames q.2 t).map fun x=>(q.2,t,x)) (fst Ts T) onePair)
  let args := (fst S T).snd'.prod (snd S T)
  have rowFor : ComputableInPolyTime (fun q : TallyState×TallyRow=>q.1.2.flatMap fun t=>(pairNames q.2 t).map fun x=>(q.2,t,x))
      (encPair S T) Ks := (oneRow.comp args).of_enc_eq (fun _=>by simp [List.flatMap_def,Function.comp_def])
  let all := mapWithInput (f:=fun (s : TallyState) r=>s.2.flatMap fun t=>(pairNames r t).map fun x=>(r,t,x)) (snd G Ts)
    rowFor
  exact ((flatten K).comp all).of_enc_eq (fun _=>by simp [tickets,List.flatMap_def])

theorem legal_poly : ComputableInPolyTime (fun q : TallyState×Ticket=>legal q.1 q.2) SK B := by
  let rows := (fst S K).snd'
  let r := (snd S K).fst'
  let q := (snd S K).snd'.fst'
  exact bool_and' (bool_and' (contains rows r) (contains rows q)) (bool_not.comp (beq r q))

theorem install_poly : ComputableInPolyTime (fun q : (TallyState×Ticket)×TallyRow=>install q.1.1 q.1.2 q.2) (encPair SK T) S := by
  let src := fst SK T
  let t := src.snd'
  let old := rest_poly.comp (src.fst'.prod (t.fst'.prod t.snd'.fst'))
  exact src.fst'.fst'.prod (cons' (snd SK T) old)

attribute [local irreducible] Bundle.reduce install in
theorem trial_poly : ComputableInPolyTime (fun q : (Nat×TallyState)×Ticket=>trial q.1.1 q.1.2 q.2) Query O := by
  let src := fst Q K
  let ticket := snd Q K
  let ctx := src.snd'.prod ticket
  let external := interface_poly.comp ctx
  let rows := cons' ticket.fst' (cons' ticket.snd'.fst' (const (encOut:=Ts) []))
  let result := Bundle.reduce_poly.comp (src.fst'.prod (external.prod rows))
  let a := fst Query T
  let installed := install_poly.comp ((ctx.comp a).prod (snd Query T))
  let old := TallyBank.Closure.rank_poly.comp ((src.comp a).snd'.snd')
  let new := TallyBank.Closure.rank_poly.comp installed.snd'
  have body : ComputableInPolyTime (fun z : ((Nat×TallyState)×Ticket)×TallyRow=>
      let out := install z.1.1.2 z.1.2 z.2
      if rank out.2<rank z.1.1.2.2 then some out else none) (encPair Query T) O :=
    ((unary_lt' new old).ite ((optionSome S).comp installed) (const none)).of_enc_eq (fun _=>by simp [Function.comp_apply])
  let finish := optionElimWithInput (body:=fun (z : (Nat×TallyState)×Ticket) r=>
      let out := install z.1.2 z.2 r
      if rank out.2<rank z.1.2.2 then some out else none) result (const none) body
  exact ((legal_poly.comp ctx).ite finish (const none)).of_enc_eq (fun z=>by
    cases h : Bundle.reduce z.1.1 (interface z.1.2 z.2) [z.2.1,z.2.2.1] <;> simp [trial,h,Function.comp_apply])

theorem choose_poly : ComputableInPolyTime (fun q : Nat×TallyState=>choose q.1 q.2) Q O :=
  findSome_poly (offer:=fun (q : Nat×TallyState) t=>trial q.1 q.2 t) (tickets_poly.comp (snd U S)) trial_poly

#print axioms hidden_group_poly
#print axioms tickets_poly
#print axioms trial_poly
#print axioms choose_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Bundle.Pair
