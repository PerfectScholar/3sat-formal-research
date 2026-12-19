import ResidualDenseRecovery
import ResidualDenseCoreNative

/-! Charge detection, block queries, and the final authorization check on binary names. -/
namespace CanonicalResidual.DenseRecovery

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encRow := BatchBinary.encRow
private abbrev encTriple := encPair encNat (encPair encNat encNat)
private abbrev encTest := encPair encCNF encTriple
private abbrev encHub := encPair encCNF encNat
private abbrev encCheck := encPair encCNF (encPair encCNF encNat)
private abbrev encLit := BatchBinary.encLit

@[fun_prop]
private theorem hasName_poly :
    ComputableInPolyTime (fun p : Nat × Clause Nat => hasName p.1 p.2)
      (encPair encNat encRow) encBool := by
  unfold hasName
  fun_prop

@[fun_prop]
private theorem triple_poly :
    ComputableInPolyTime (fun p : (Nat × Nat × Nat) × Clause Nat => triple p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encTriple encRow) encBool := by
  unfold triple
  fun_prop

@[fun_prop]
private theorem negative_poly : ComputableInPolyTime negative encRow encBool := by
  unfold negative
  fun_prop

private theorem edge_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat × Nat) => edge p.1 p.2.1 p.2.2.1 p.2.2.2)
      encTest encBool := by
  let names := snd encCNF encTriple
  let ctx := fst encTest encRow
  let row := snd encTest encRow
  have scan : ComputableInPolyTime
      (fun p : CNF Nat × (Nat × Nat × Nat) =>
        p.1.any (fun r => triple p.2.1 p.2.2.1 p.2.2.2 r && negative r)) encTest encBool :=
    anyWithInput (fst encCNF encTriple)
      (bool_and' (triple_poly.comp (ctx.snd'.prod row)) (negative_poly.comp row))
  exact bool_and' (bool_and' (bool_and'
    (bool_not.comp (beq names.snd'.fst' names.fst'))
    (bool_not.comp (beq names.snd'.snd' names.fst')))
    (bool_not.comp (beq names.snd'.fst' names.snd'.snd'))) scan

private theorem hubPair_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat × Nat) =>
      (p.2.2.1 == p.2.1) || (p.2.2.2 == p.2.1) || (p.2.2.1 == p.2.2.2) ||
      p.1.any (triple p.2.1 p.2.2.1 p.2.2.2)) encTest encBool := by
  let names := snd encCNF encTriple
  have scan : ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat × Nat) =>
      p.1.any (triple p.2.1 p.2.2.1 p.2.2.2)) encTest encBool :=
    anyWithInput (fst encCNF encTriple)
      (triple_poly.comp ((fst encTest encRow).snd'.prod (snd encTest encRow)))
  exact bool_or' (bool_or' (bool_or' (beq names.snd'.fst' names.fst')
    (beq names.snd'.snd' names.fst')) (beq names.snd'.fst' names.snd'.snd')) scan

set_option maxHeartbeats 650000 in
private theorem hubTest_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => hubTest p.1 p.2) encHub encBool := by
  let scanCtx := encPair encHub encNat
  let ctx := fst scanCtx encNat
  let innerArgs : ComputableInPolyTime
      (fun p : ((CNF Nat × Nat) × Nat) × Nat => (p.1.1.1,p.1.1.2,p.1.2,p.2))
      (encPair scanCtx encNat) encTest :=
    ctx.fst'.fst'.prod (ctx.fst'.snd'.prod (ctx.snd'.prod (snd scanCtx encNat)))
  have inner : ComputableInPolyTime (fun p : (CNF Nat × Nat) × Nat =>
        p.1.1.distinctVars.all (fun v =>
          (p.2 == p.1.2) || (v == p.1.2) || (p.2 == v) || p.1.1.any (triple p.1.2 p.2 v)))
      scanCtx encBool :=
    allWithInput ((CNF.computableInPolyTime_distinctVars encNat).comp (fst encHub encNat).fst')
      (hubPair_poly.comp innerArgs)
  exact allWithInput ((CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encNat)) inner

theorem locate_poly : ComputableInPolyTime locate encCNF (encOption encNat) :=
  findWithInput (test := hubTest) (CNF.computableInPolyTime_distinctVars encNat) hubTest_poly

set_option maxHeartbeats 650000 in
private theorem sameBlock_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat × Nat) => sameBlock p.1 p.2.1 p.2.2.1 p.2.2.2)
      encTest encBool := by
  let scanCtx := fst encTest encNat
  let name := snd encTest encNat
  let data := scanCtx.snd'
  have first : ComputableInPolyTime
      (fun p : (CNF Nat × (Nat × Nat × Nat)) × Nat =>
        (p.1.1,p.1.2.1,p.1.2.2.1,p.2)) (encPair encTest encNat) encTest :=
    scanCtx.fst'.prod (data.fst'.prod (data.snd'.fst'.prod name))
  have second : ComputableInPolyTime
      (fun p : (CNF Nat × (Nat × Nat × Nat)) × Nat =>
        (p.1.1,p.1.2.1,p.1.2.2.2,p.2)) (encPair encTest encNat) encTest :=
    scanCtx.fst'.prod (data.fst'.prod (data.snd'.snd'.prod name))
  have scan : ComputableInPolyTime
      (fun p : CNF Nat × (Nat × Nat × Nat) => p.1.distinctVars.any
        (fun w => edge p.1 p.2.1 p.2.2.1 w && edge p.1 p.2.1 p.2.2.2 w)) encTest encBool :=
    anyWithInput ((CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encTriple))
      (bool_and' (edge_poly.comp first) (edge_poly.comp second))
  let names := (snd encCNF encTriple).snd'
  exact bool_or' (bool_or' (beq names.fst' names.snd') edge_poly) scan

attribute [local fun_prop] edge_poly

@[fun_prop]
private theorem center_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat) => center p.1 p.2.1 p.2.2)
      (encPair encCNF (encPair encNat encNat)) encBool := by
  unfold center
  fun_prop

set_option maxHeartbeats 750000 in
private theorem crosses_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Nat) × Clause Nat => crosses p.1.1 p.1.2 p.2)
      (encPair encHub encRow) encBool := by
  let encInput := encPair encHub encRow
  let encOuter := encPair encInput encLit
  let ctx := fst encOuter encLit
  let lit := snd encOuter encLit
  have args : ComputableInPolyTime
      (fun p : (((CNF Nat × Nat) × Clause Nat) × Literal Nat) × Literal Nat =>
        (p.1.1.1.1,p.1.1.1.2,p.1.2.1,p.2.1)) (encPair encOuter encLit) encTest :=
    ctx.fst'.fst'.fst'.prod (ctx.fst'.fst'.snd'.prod (ctx.snd'.fst'.prod lit.fst'))
  have inner : ComputableInPolyTime (fun p : ((CNF Nat × Nat) × Clause Nat) × Literal Nat =>
        p.1.2.all (fun q => (p.2.1 == q.1) || !sameBlock p.1.1.1 p.1.1.2 p.2.1 q.1))
      encOuter encBool :=
    allWithInput (fst encInput encLit).snd'
      (bool_or' (beq ctx.snd'.fst' lit.fst') (bool_not.comp (sameBlock_poly.comp args)))
  have scan : ComputableInPolyTime (fun p : (CNF Nat × Nat) × Clause Nat =>
        p.2.all (fun l => p.2.all (fun q => (l.1 == q.1) || !sameBlock p.1.1 p.1.2 l.1 q.1)))
      encInput encBool := allWithInput (snd encHub encRow) inner
  have avoids := hasName_poly.comp ((fst encHub encRow).snd'.prod (snd encHub encRow))
  exact bool_and' (bool_not.comp avoids) scan

theorem crossingRows_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => crossingRows p.1 p.2) encHub encCNF := by
  have rows : ComputableInPolyTime (fun p : CNF Nat × Nat => p.1) encHub (encList encRow) :=
    fst encCNF encNat
  have scan : ComputableInPolyTime
      (fun p : CNF Nat × Nat => p.1.filter (crosses p.1 p.2)) encHub (encList encRow) :=
    filterWithInput (encIn := encHub) (encA := encRow) (list := fun p => p.1)
      (test := fun p r => crosses p.1 p.2 r) rows crosses_poly
  exact scan.of_enc_eq (fun _ => rfl)

@[fun_prop]
private theorem value_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat) => value p.1 p.2.1 p.2.2)
      (encPair encCNF (encPair encNat encNat)) encBool := by
  unfold value
  fun_prop

@[fun_prop]
private theorem pays_poly :
    ComputableInPolyTime (fun p : (CNF Nat × (CNF Nat × Nat)) × Clause Nat =>
      pays p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair encCheck encRow) encBool := by
  unfold pays
  fun_prop

@[fun_prop]
private theorem verified_poly :
    ComputableInPolyTime (fun p : CNF Nat × (CNF Nat × Nat) => verified p.1 p.2.1 p.2.2)
      encCheck encBool := by
  unfold verified
  fun_prop

private theorem recoverAt_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => recoverAt p.1 p.2) encHub (encOption encCNF) := by
  let selected := crossingRows_poly
  have check := verified_poly.comp' ((fst encCNF encNat).prod (selected.prod (snd encCNF encNat)))
  exact check.ite ((optionSome encCNF).comp selected) (const none)

theorem recover_poly : ComputableInPolyTime recover encCNF (encOption encCNF) := by
  refine (optionElimWithInput (body := recoverAt) locate_poly (const none) recoverAt_poly).of_enc_eq ?_
  intro f
  unfold recover
  cases locate f <;> rfl

end CanonicalResidual.DenseRecovery

#print axioms CanonicalResidual.DenseRecovery.locate_poly
#print axioms CanonicalResidual.DenseRecovery.recover_poly
