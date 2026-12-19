import ResidualScopeGuardWitnessBatch
import ResidualPureSweepNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.BinarySubstitution (Bridge)

set_option maxHeartbeats 1300000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair L L
private abbrev K := encOption L
private abbrev O := encOption K
private abbrev Item := encPair N O
private abbrev T := encList Item
private abbrev P := encPair Ns C
private abbrev Q := encPair P N

theorem pool_poly : ComputableInPolyTime pool C Ns := by
  have good : ComputableInPolyTime positive R B := by
    unfold positive
    exact allWithInput (test := fun (_ : Clause Nat) (l : Literal Nat) => l.2)
      id' (snd R L).snd'
  have keepPos := filterWithInput (test := fun (_ : CNF Nat) r => positive r) id' (good.comp (snd C R))
  exact (CNF.computableInPolyTime_distinctVars N).comp keepPos

private theorem purePos_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => purePos p.1 p.2)
    (encPair C N) B := by
  let q := fst (encPair C N) R
  let row := snd (encPair C N) R
  have excludes : ComputableInPolyTime (fun p : (CNF Nat × Nat) × Clause Nat =>
      !p.2.contains (p.1.2,false)) (encPair (encPair C N) R) B := by
    exact bool_not.comp (contains row (q.snd'.prod (const false)))
  unfold purePos
  exact allWithInput (test := fun (p : CNF Nat × Nat) r => !r.contains (p.2,false))
    (fst C N) excludes

private theorem suitable_poly : ComputableInPolyTime
    (fun p : ((List Nat × CNF Nat) × Nat) × Bridge => suitable p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair Q E) B := by
  let p := fst Q E
  let e := snd Q E
  have same := beq e.fst' (p.snd'.prod (const false))
  have safe := bool_not.comp (contains p.fst'.fst' e.snd'.fst')
  have valid := BinarySubstitution.valid_poly.comp (p.fst'.snd'.prod e)
  exact bool_and' (bool_and' same safe) valid

theorem chooseRule_poly : ComputableInPolyTime
    (fun p : (List Nat × CNF Nat) × Nat => chooseRule p.1.1 p.1.2 p.2) Q O := by
  let f := (fst P N).snd'
  have pure := purePos_poly.comp (f.prod (snd P N))
  have candidate := BinarySubstitution.candidates_poly.comp f
  have search := findWithInput (test := fun (p : (List Nat × CNF Nat) × Nat) b =>
    suitable p.1.1 p.1.2 p.2 b) candidate suitable_poly
  have mapped := optionMapWithInput (f := fun (_ : (List Nat × CNF Nat) × Nat) (b : Bridge) => some b.2)
    search ((optionSome L).comp (snd Q E).snd')
  exact pure.ite (const (some none)) mapped

private theorem plans_poly : ComputableInPolyTime plans C T := by
  let v := snd P N
  have produce := mapWithInput (f := fun (p : List Nat × CNF Nat) v => (v,chooseRule p.1 p.2 v))
    (fst Ns C) (v.prod chooseRule_poly)
  exact produce.comp (pool_poly.prod id')

theorem lookup_poly : ComputableInPolyTime (fun p : Table × Nat => lookup p.1 p.2)
    (encPair T N) O := by
  let q := fst (encPair T N) Item
  let row := snd (encPair T N) Item
  have search := findWithInput (test := fun (p : Table × Nat) r => r.1 == p.2) (fst T N)
    (beq row.fst' q.snd')
  exact optionGetDWithInput (optionMapWithInput (f := fun (_ : Table × Nat) (r : Nat × Option Rule) => r.2)
    search row.snd') (const none)

private theorem releases_poly : ComputableInPolyTime (fun p : Table × Literal Nat => releases p.1 p.2)
    (encPair T L) B := by
  let subject := snd T L
  have rule := lookup_poly.comp ((fst T L).prod subject.fst')
  let ctx := fst (encPair T L) K
  let k := snd (encPair T L) K
  have act := (beq k (const none)).ite (const true) (bool_not.comp ctx.snd'.snd')
  have run := optionElimWithInput (body := fun (p : Table × Literal Nat) rule =>
    if rule == none then true else !p.2.2) rule (const false) act
  exact run.of_enc_eq (fun p => by
    cases h : lookup p.1 p.2.1 with
    | none => simp [releases,h]
    | some k => cases k <;> simp [releases,h])

private theorem translate_poly : ComputableInPolyTime (fun p : Table × Literal Nat => translate p.1 p.2)
    (encPair T L) L := by
  let subject := snd T L
  have rule := lookup_poly.comp ((fst T L).prod subject.fst')
  have act := optionGetDWithInput (snd (encPair T L) K) (fst (encPair T L) K).snd'
  have run := optionElimWithInput (body := fun (p : Table × Literal Nat) rule => rule.getD p.2)
    rule subject act
  exact run.of_enc_eq (fun p => by
    cases h : lookup p.1 p.2.1 with
    | none => simp [translate,h]
    | some k => cases k <;> simp [translate,h])

private theorem keep_poly : ComputableInPolyTime (fun p : Table × Clause Nat => keep p.1 p.2)
    (encPair T R) B := by
  have released := anyWithInput (test := fun (p : Table × Clause Nat) l => releases p.1 l)
    (snd T R) (releases_poly.comp ((fst (encPair T R) L).fst'.prod (snd (encPair T R) L)))
  exact bool_not.comp released

theorem rewrite_poly : ComputableInPolyTime (fun p : Table × CNF Nat => rewrite p.1 p.2)
    (encPair T C) C := by
  let pair := (fst (encPair T C) R).fst'.prod (snd (encPair T C) R)
  have kept := filterWithInput (test := fun (p : Table × CNF Nat) r => keep p.1 r)
    (snd T C) (keep_poly.comp pair)
  have row := mapWithInput (f := fun (p : Table × Clause Nat) l => translate p.1 l)
    (snd T R) (translate_poly.comp ((fst (encPair T R) L).fst'.prod (snd (encPair T R) L)))
  exact mapWithInput (f := fun (p : Table × CNF Nat) r => r.map (translate p.1)) kept (row.comp pair)

theorem contract_poly : ComputableInPolyTime contract C C := rewrite_poly.comp (plans_poly.prod id')

theorem cleanup_poly : ComputableInPolyTime cleanup C C := PureSweep.sweep_poly.comp contract_poly

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch
