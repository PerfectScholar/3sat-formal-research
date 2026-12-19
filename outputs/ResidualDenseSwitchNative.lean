import ResidualDenseSwitchRecovery
import ResidualDenseRecoveryNative

/-! Charge signed link detection, polarity correction and recovery in the binary model. -/
namespace CanonicalResidual.DenseSwitchRecovery

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DenseRecovery (hasName)

private abbrev HubContext := CNF Nat × Nat × Bool
private abbrev encFlags := encPair encNat encBool
private abbrev encCtx := encPair encCNF encFlags
private abbrev encNames := encPair encNat encNat
private abbrev encPairQuery := encPair encCtx encNames
private abbrev encFirst := encPair encCtx encNat
private abbrev encSecond := encPair encFirst encNat
private abbrev encThird := encPair encSecond encNat
private abbrev encTest := encPair encCNF encNames
private abbrev encHub := encPair encCNF encNat
private abbrev encRow := BatchBinary.encRow

private theorem hasName_poly :
    ComputableInPolyTime (fun p : Nat × Clause Nat => hasName p.1 p.2)
      (encPair encNat encRow) encBool := by
  unfold hasName
  fun_prop

set_option maxHeartbeats 650000 in
private theorem linkPhase_poly :
    ComputableInPolyTime (fun p : HubContext × (Nat × Nat) =>
      linkPhase p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) encPairQuery encBool := by
  let data := fst encCtx encNames
  let ns := snd encCtx encNames
  let h := data.snd'.fst'
  let ctx := fst encPairQuery encRow
  let row := snd encPairQuery encRow
  have hubLit := PureSweep.contains_poly.comp (row.prod ctx.fst'.snd')
  have first := hasName_poly.comp (ctx.snd'.fst'.prod row)
  have second := hasName_poly.comp (ctx.snd'.snd'.prod row)
  have scan : ComputableInPolyTime (fun p : HubContext × (Nat × Nat) =>
        p.1.1.any fun r => r.contains (p.1.2.1,p.1.2.2) && hasName p.2.1 r && hasName p.2.2 r)
      encPairQuery encBool :=
    anyWithInput data.fst' (bool_and' (bool_and' hubLit first) second)
  exact bool_and' (bool_and' (bool_and' (bool_not.comp (beq ns.fst' h))
    (bool_not.comp (beq ns.snd' h))) (bool_not.comp (beq ns.fst' ns.snd'))) scan

set_option maxHeartbeats 1000000 in
private theorem triangle_poly :
    ComputableInPolyTime (fun p : HubContext => triangle p.1 p.2.1 p.2.2) encCtx encBool := by
  let ctx := fst encSecond encNat
  let third := snd encSecond encNat
  have uw : ComputableInPolyTime (fun p : ((HubContext × Nat) × Nat) × Nat =>
        (p.1.1.1,p.1.1.2,p.2)) encThird encPairQuery :=
    ctx.fst'.fst'.prod (ctx.fst'.snd'.prod third)
  have vw : ComputableInPolyTime (fun p : ((HubContext × Nat) × Nat) × Nat =>
        (p.1.1.1,p.1.2,p.2)) encThird encPairQuery :=
    ctx.fst'.fst'.prod (ctx.snd'.prod third)
  let names := CNF.computableInPolyTime_distinctVars encNat
  let p := fst encFirst encNat
  have thirdScan : ComputableInPolyTime (fun x : (HubContext × Nat) × Nat =>
        x.1.1.1.distinctVars.any fun w =>
          linkPhase x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 w &&
          linkPhase x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.2 w)
      encSecond encBool :=
    anyWithInput (names.comp p.fst'.fst') (bool_and' (linkPhase_poly.comp uw) (linkPhase_poly.comp vw))
  have uv : ComputableInPolyTime (fun x : (HubContext × Nat) × Nat =>
        (x.1.1,x.1.2,x.2)) encSecond encPairQuery := p.fst'.prod (p.snd'.prod (snd encFirst encNat))
  have secondScan : ComputableInPolyTime (fun x : HubContext × Nat =>
        x.1.1.distinctVars.any fun v => linkPhase x.1.1 x.1.2.1 x.1.2.2 x.2 v &&
          x.1.1.distinctVars.any fun w => linkPhase x.1.1 x.1.2.1 x.1.2.2 x.2 w &&
            linkPhase x.1.1 x.1.2.1 x.1.2.2 v w) encFirst encBool :=
    anyWithInput (names.comp (fst encCtx encNat).fst') (bool_and' (linkPhase_poly.comp uv) thirdScan)
  exact anyWithInput (names.comp (fst encCNF encFlags)) secondScan

private theorem mismatch_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat) => mismatch p.1 p.2.1 p.2.2) encTest encBool := by
  let names := (fst encTest encRow).snd'
  let row := snd encTest encRow
  have probe (a b : Bool) : ComputableInPolyTime (fun p : (CNF Nat × (Nat × Nat)) × Clause Nat =>
        p.2.contains (p.1.2.1,a) && p.2.contains (p.1.2.2,b)) (encPair encTest encRow) encBool :=
    bool_and' (PureSweep.contains_poly.comp (row.prod (names.fst'.prod (const a))))
      (PureSweep.contains_poly.comp (row.prod (names.snd'.prod (const b))))
  exact anyWithInput (fst encCNF encNames) (bool_or' (probe true false) (probe false true))

private theorem correctionWith_poly :
    ComputableInPolyTime (fun p : HubContext × Nat => correctionWith p.1 p.2) encFirst encBool := by
  let data := fst encCtx encNat
  let v := snd encCtx encNat
  let h := data.snd'.fst'
  let phase := data.snd'.snd'
  have context : ComputableInPolyTime (fun p : HubContext × Nat =>
      (p.1.1,p.1.2.1,p.2)) encFirst encTest := data.fst'.prod (h.prod v)
  exact (beq v h).ite phase (bool_xor.comp (phase.prod (mismatch_poly.comp context)))

set_option maxHeartbeats 650000 in
theorem normalize_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => normalize p.1 p.2) encHub encCNF := by
  let f := fst encCNF encNat
  let h := snd encCNF encNat
  have triangleInput : ComputableInPolyTime (fun p : CNF Nat × Nat =>
      (p.1,p.2,true)) encHub encCtx := f.prod (h.prod (const true))
  have phase := bool_not.comp (triangle_poly.comp triangleInput)
  have context : ComputableInPolyTime (fun p : CNF Nat × Nat =>
      (p.1,p.2,!triangle p.1 p.2 true)) encHub encCtx :=
    f.prod (h.prod phase)
  exact (PolarityChange.formula_poly (P := HubContext) (mask := correctionWith) correctionWith_poly).comp
    (context.prod f)

theorem run_poly : ComputableInPolyTime run encCNF (encOption encCNF) := by
  have body : ComputableInPolyTime (fun p : CNF Nat × Nat => runAt p.1 p.2)
      encHub (encOption encCNF) := DenseRecovery.recover_poly.comp normalize_poly
  refine (optionElimWithInput (body := runAt) DenseRecovery.locate_poly (const none) body).of_enc_eq ?_
  intro f
  unfold run
  cases DenseRecovery.locate f <;> rfl

end CanonicalResidual.DenseSwitchRecovery

#print axioms CanonicalResidual.DenseSwitchRecovery.run_poly
