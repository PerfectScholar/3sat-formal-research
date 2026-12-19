import ResidualNAEQuadraticSignedBalancePrivateSpectrumBundle

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Bundle

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector Weight)
open Direction (TallyRow TallyRows encVector encTallyRow encTallyRows)
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev W := encPair N I
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
abbrev encEntry := encPair I (encPair I Is)
abbrev encEntries := encList encEntry
abbrev encData := encPair V (encPair V encEntries)
private abbrev E := encEntry
private abbrev Es := encEntries
private abbrev D := encData
private abbrev Test := encPair Es (encPair I I)
private abbrev Permit := encPair Es (encPair Is I)
private abbrev A := encPair V I
private abbrev R := encPair A (encPair A Is)
private abbrev Rs := encList R
private abbrev Source := encPair Ns Ts
private abbrev Prepared := encPair V (encPair V Rs)
private abbrev OD := encOption D
private abbrev OT := encOption T
abbrev encQuery := encPair U Source

theorem accepts_poly : ComputableInPolyTime (fun q : Entries×Int×Int=>accepts q.1 q.2.1 q.2.2) Test B := by
  let src := fst Test E
  let e := snd Test E
  let value := intBin_add' (intBin_mul' e.fst' src.snd'.fst') (intBin_mul' e.snd'.fst' src.snd'.snd')
  exact allWithInput (test:=fun (q : Entries×Int×Int) e=>e.2.2.contains (e.1*q.2.1+e.2.1*q.2.2))
    (fst Es (encPair I I)) (contains e.snd'.snd' value)

attribute [local irreducible] accepts in
theorem permits_poly : ComputableInPolyTime (fun q : Entries×List Int×Int=>permits q.1 q.2.1 q.2.2) Permit B := by
  let src := fst Permit I
  let args := src.fst'.prod (src.snd'.snd'.prod (snd Permit I))
  exact anyWithInput (test:=fun (q : Entries×List Int×Int) z=>accepts q.1 q.2.2 z)
    (snd Es (encPair Is I)).fst' (accepts_poly.comp args)

theorem project_poly : ComputableInPolyTime (fun q : Nat×Data=>project q.1 q.2) (encPair U D) T := by
  let cap := fst U D
  let src := snd U D
  let reachable := TallyProject.reachable_poly.comp (cap.prod src.snd'.fst')
  let box := TallyProject.box_poly.comp cap
  let payload := src.snd'.snd'.prod (reachable.prod box)
  let P := encPair Es (encPair Is Is)
  let q := fst P I
  let test := permits_poly.comp (q.fst'.prod (q.snd'.fst'.prod (snd P I)))
  let out := filterWithInput (test:=fun (q : Entries×List Int×List Int) t=>permits q.1 q.2.1 t)
    (snd Es (encPair Is Is)).snd' test
  exact src.fst'.prod (out.comp payload)

theorem axis_poly : ComputableInPolyTime axis V A :=
  Direction.direction_poly.prod (((listIsEmpty' W).comp Direction.direction_poly).ite (const 0) Direction.factor_poly)

theorem report_poly : ComputableInPolyTime (fun q : List Nat×TallyRow=>report q.1 q.2) (encPair Ns T) R := by
  let outside := fst Ns T
  let r := snd Ns T
  let raw := outside.prod r.fst'
  exact (axis_poly.comp (TallyProject.public_poly.comp raw)).prod
    ((axis_poly.comp (TallyProject.hidden_poly.comp raw)).prod r.snd')

attribute [local irreducible] report in
theorem reports_poly : ComputableInPolyTime (fun q : List Nat×TallyRows=>q.2.map (report q.1)) Source Rs := by
  have step : ComputableInPolyTime (fun q : (List Nat×TallyRows)×TallyRow=>report q.1.1 q.2) (encPair Source T) R :=
    report_poly.comp ((fst Source T).fst'.prod (snd Source T))
  exact mapWithInput (f:=fun (q : List Nat×TallyRows) r=>report q.1 r) (snd Ns Ts) step

theorem choose_key_poly : ComputableInPolyTime chooseKey Vs V :=
  (headD (encA:=V) []).comp (filter (bool_not.comp (listIsEmpty' W)))

theorem compatible_poly : ComputableInPolyTime (fun q : Vector×Axis=>compatible q.1 q.2) (encPair V A) B := by
  let v := (snd V A).fst'
  exact bool_or' ((listIsEmpty' W).comp v) (beq v (fst V A))

theorem report_fits_poly : ComputableInPolyTime (fun q : (Vector×Vector)×Report=>reportFits q.1.1 q.1.2 q.2)
    (encPair (encPair V V) R) B := by
  let p := fst (encPair V V) R
  let r := snd (encPair V V) R
  exact bool_and' (compatible_poly.comp (p.fst'.prod r.fst')) (compatible_poly.comp (p.snd'.prod r.snd'.fst'))

theorem entry_poly : ComputableInPolyTime entry R E :=
  (fst A (encPair A Is)).snd'.prod ((snd A (encPair A Is)).fst'.snd'.prod (snd A (encPair A Is)).snd')

theorem compiled_poly : ComputableInPolyTime (fun q : List Nat×TallyRows=>compile q.1 q.2) Source OD := by
  let p := choose_key_poly.comp (map (fst A (encPair A Is)).fst')
  let h := choose_key_poly.comp (map (snd A (encPair A Is)).fst'.fst')
  let assemble := p.prod (h.prod (id' (encIn:=Rs)))
  let q := fst Prepared R
  let keys := q.fst'.prod q.snd'.fst'
  let good := allWithInput (test:=fun (q : Vector×Vector×Reports) r=>reportFits q.1 q.2.1 r)
    (snd V (encPair V Rs)).snd' (report_fits_poly.comp (keys.prod (snd Prepared R)))
  let output := (fst V (encPair V Rs)).prod ((snd V (encPair V Rs)).fst'.prod
    ((map entry_poly).comp (snd V (encPair V Rs)).snd'))
  exact (good.ite ((optionSome D).comp output) (const none)).comp (assemble.comp reports_poly)

theorem reduce_poly : ComputableInPolyTime (fun q : Nat×List Nat×TallyRows=>reduce q.1 q.2.1 q.2.2) encQuery OT :=
  optionMapWithInput (f:=fun (q : Nat×List Nat×TallyRows) d=>project q.1 d)
    (compiled_poly.comp (snd U Source)) (project_poly.comp ((fst encQuery D).fst'.prod (snd encQuery D)))

#print axioms project_poly
#print axioms compiled_poly
#print axioms reduce_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Bundle
