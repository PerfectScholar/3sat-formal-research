import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyBank

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Direction (TallyRow TallyRows TallyState encVector encTallyRow encTallyRows encTallyState)
open CanonicalResidual.PhaseJoin.AffineRows (labels_poly)
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev Ns := encList N
private abbrev V := encVector
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev G := XORSAT.encoding
private abbrev S := encTallyState
private abbrev A := encPair S T
private abbrev Q := encPair U S

theorem outside_poly : ComputableInPolyTime (fun q : TallyState×TallyRow=>outside q.1 q.2) A Ns := by
  let keep := filterWithInput (test:=fun (q : TallyState×TallyRow) r=>r != q.2) (fst S T).snd'
    (bool_not.comp (beq (snd A T) (fst A T).snd'))
  let names := TallyProject.names_poly.comp (fst V Is)
  let flat := (flatten N).comp ((map names).comp keep)
  exact (listAppend' (labels_poly.comp (fst S T).fst') flat).of_enc_eq (fun _=>by
    simp [outside,List.flatMap_def,Function.comp_def,rowNames])

theorem hidden_names_poly : ComputableInPolyTime (fun q : TallyState×TallyRow=>hiddenNames q.1 q.2) A Ns :=
  TallyProject.names_poly.comp (TallyProject.hidden_poly.comp (outside_poly.prod (snd S T).fst'))

theorem projected_poly : ComputableInPolyTime (fun q : (Nat×TallyState)×TallyRow=>projected q.1.1 q.1.2 q.2)
    (encPair Q T) T := by
  let ctx := fst Q T
  let r := snd Q T
  let labels := outside_poly.comp (ctx.snd'.prod r)
  exact TallyProject.project_poly.comp (ctx.fst'.prod (r.prod labels))

theorem project_all_poly : ComputableInPolyTime (fun q : Nat×TallyState=>projectAll q.1 q.2) Q S :=
  (snd U S).fst'.prod (mapWithInput (f:=fun (q : Nat×TallyState) r=>projected q.1 q.2 r) (snd U S).snd' projected_poly)

theorem normalize_poly : ComputableInPolyTime normalize T T := by
  let v := fst V Is
  exact (Direction.direction_poly.comp v).prod (Direction.scaled_domain_poly.comp ((snd V Is).prod (Direction.factor_poly.comp v)))

theorem normalize_all_poly : ComputableInPolyTime normalizeAll Ts Ts := Direction.fuse_poly.comp (map normalize_poly)

theorem trim_row_poly : ComputableInPolyTime (fun q : Nat×TallyRow=>trimRow q.1 q.2) (encPair U T) Ts := by
  let X := encPair T Is
  let r := snd U T
  let all := TallyProject.reachable_poly.comp ((fst U T).prod r.fst')
  let stage := r.prod all
  let test := contains (fst X I).fst'.snd' (snd X I)
  let full := allWithInput (test:=fun (q : TallyRow×List Int) z=>q.1.2.contains z) (snd T Is) test
  let kept := filterWithInput (test:=fun (q : TallyRow×List Int) z=>q.1.2.contains z) (snd T Is) test
  let empty := (listIsEmpty' I).comp kept
  let row := (fst T Is).fst'.prod kept
  let singleton := cons' row (const (encOut:=Ts) [])
  exact (full.ite (const []) (empty.ite (const [([],[])]) singleton)).comp stage

theorem trim_all_poly : ComputableInPolyTime (fun q : Nat×TallyRows=>trimAll q.1 q.2) (encPair U Ts) Ts := by
  let args := (fst (encPair U Ts) T).fst'.prod (snd (encPair U Ts) T)
  let blocks := mapWithInput (f:=fun (q : Nat×TallyRows) r=>trimRow q.1 r) (snd U Ts) (trim_row_poly.comp args)
  exact ((flatten T).comp blocks).of_enc_eq (fun _=>by simp [trimAll,List.flatMap_def,Function.comp_apply])

theorem step_poly : ComputableInPolyTime (fun q : Nat×TallyState=>step q.1 q.2) Q S :=
  (snd U S).fst'.prod (trim_all_poly.comp ((fst U S).prod (normalize_all_poly.comp project_all_poly.snd')))

#print axioms outside_poly
#print axioms project_all_poly
#print axioms trim_all_poly
#print axioms step_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank
