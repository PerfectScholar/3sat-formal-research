
import ResidualBinarySaturationSharedWitnessSolver
import ResidualBinarySaturationSharedMatchingNative
import ResidualChainMatchingModelNative

namespace CanonicalResidual.LocalBinary.SharedAssembly

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open RelationalPorts (Context follow_poly projectContext_poly)
open TwoTerminal (Names)

set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Sc := encList Ns
private abbrev Bits := encList B
private abbrev Table := encList Bits
private abbrev X := encPair C (encPair Ns C)
private abbrev Y := encPair C Ns
private abbrev K := encPair Ns R

private theorem evalLit_poly : ComputableInPolyTime (fun p : Names × Literal Nat => p.2.eval p.1.contains)
    (encPair Ns L) B :=
  beq (contains (fst Ns L) (snd Ns L).fst') (snd Ns L).snd'

private theorem evalRow_poly : ComputableInPolyTime (fun p : Names × Clause Nat => p.2.eval p.1.contains) K B := by
  have machine := anyWithInput (test := fun (p : Names × Clause Nat) (l : Literal Nat) =>
    l.eval p.1.contains) (snd Ns R) (evalLit_poly.comp ((fst K L).fst'.prod (snd K L)))
  exact machine.of_enc_eq (fun _ => rfl)

theorem modelEval_poly : ComputableInPolyTime (fun p : CNF Nat × Names => modelEval p.1 p.2) Y B := by
  have machine := allWithInput (test := fun (p : CNF Nat × Names) (r : Clause Nat) =>
    r.eval p.2.contains) (fst C Ns) (evalRow_poly.comp ((fst Y R).snd'.prod (snd Y R)))
  exact machine.of_enc_eq (fun _ => rfl)

private theorem readBits_poly : ComputableInPolyTime (fun p : Names × List Bool => readBits p.1 p.2)
    (encPair Ns Bits) Ns := by
  have one : ComputableInPolyTime (fun p : Nat × Bool => if p.2 then some p.1 else none)
      (encPair N B) (encOption N) :=
    (snd N B).ite ((optionSome N).comp (fst N B)) (const none)
  have choose := CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples.filterMapWith
    (model := fun (_ : List (Nat × Bool)) (v : Nat × Bool) => if v.2 then some v.1 else none) id'
    (one.comp (snd (encList (encPair N B)) (encPair N B)))
  exact (choose.comp (ComputableInPolyTime.zip N B)).of_enc_eq (fun _ => rfl)

theorem localTruth_poly (k : Nat) : ComputableInPolyTime (fun p : CNF Nat × Names => localTruth k p.1 p.2)
    Y Ns := by
  let c := fst Y Bits
  let w := snd Y Bits
  have evaluate := modelEval_poly.comp (c.fst'.prod (readBits_poly.comp (c.snd'.prod w)))
  have find := findWithInput (test := fun (p : CNF Nat × Names) w => modelEval p.1 (readBits p.2 w))
    (const (encOut := Table) (words k)) evaluate
  have result := optionMapWithInput (f := fun (p : CNF Nat × Names) w => readBits p.2 w)
    find (readBits_poly.comp (c.snd'.prod w))
  exact (optionGetDWithInput result (const [])).of_enc_eq (fun _ => rfl)

private theorem markedRow_poly : ComputableInPolyTime
    (fun p : Names × Clause Nat => p.2.all (fun l => p.1.contains l.1)) K B :=
  allWithInput (test := fun (p : Names × Clause Nat) l => p.1.contains l.1) (snd Ns R)
    (contains (fst K L).fst' (snd K L).fst')

private theorem insideRows_poly : ComputableInPolyTime
    (fun p : CNF Nat × Names => insideRows p.1 p.2) Y C := by
  have machine := filterWithInput (test := fun (p : CNF Nat × Names) (r : Clause Nat) =>
    r.all (fun l => p.2.contains l.1)) (fst C Ns) (markedRow_poly.comp ((fst Y R).snd'.prod (snd Y R)))
  exact machine.of_enc_eq (fun _ => rfl)

private theorem component_poly (k : Nat) : ComputableInPolyTime
    (fun p : CNF Nat × Nat => component k p.1 p.2) (encPair C N) Ns := by
  let F := encPair C N
  let src := fst C N
  let v := snd C N
  have flood := (TwoTerminal.flood_poly k).comp (src.prod ((v.prod v).prod v))
  let x := fst F N
  let w := snd F N
  have known := (CNF.computableInPolyTime_distinctVars N).comp src
  have pass := contains (flood.comp x) w
  exact (filterWithInput (test := fun (p : CNF Nat × Nat) w =>
    (TwoTerminal.flood k p.1 (p.2,p.2) p.2).contains w) known pass).of_enc_eq (fun _ => rfl)

private theorem components_poly (k : Nat) : ComputableInPolyTime (components k) C Sc :=
  ((AutarkyProfile.dedup_poly Ns).comp
    (mapWithInput (f := fun (f : CNF Nat) v => component k f v)
      (CNF.computableInPolyTime_distinctVars N) (component_poly k))).of_enc_eq (fun _ => rfl)

private theorem insideTruth_poly (k : Nat) : ComputableInPolyTime (insideTruth k) C Ns := by
  let input := fst C Ns
  let ns := snd C Ns
  let localCnf := TwoTerminal.localRows_poly
  have localNames := (localTruth_poly k).comp (localCnf.prod ns)
  exact (flatMapWithInput (f := fun (f : CNF Nat) ns => localTruth k (TwoTerminal.localRows f ns) ns)
    (components_poly k) localNames).of_enc_eq (fun _ => rfl)

private theorem positiveCore_poly : ComputableInPolyTime (fun p : Names × Clause Nat => positiveCore p.1 p.2) K B := by
  let x := fst K L
  let l := snd K L
  exact allWithInput (test := fun (p : Names × Clause Nat) l => l.2 && !p.1.contains l.1) (snd Ns R)
    (bool_and' l.snd' (bool_not.comp (contains x.fst' l.fst')))

private theorem copied_poly : ComputableInPolyTime (fun p : CNF Nat × Names => copied p.1 p.2) Y Ns :=
  (CNF.computableInPolyTime_distinctVars N).comp (filterWithInput
    (test := fun (p : CNF Nat × Names) r => positiveCore p.2 r) (fst C Ns)
    (positiveCore_poly.comp ((fst Y R).snd'.prod (snd Y R))))

private theorem outsideBit_poly : ComputableInPolyTime
    (fun p : (Context × Names × Names) × Nat => outsideBit p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair (encPair X (encPair Ns Ns)) N) B := by
  let W := encPair X (encPair Ns Ns)
  let p := fst W N
  let v := snd W N
  have lifted := follow_poly.comp (p.fst'.prod v)
  let arg := fst (encPair W N) L
  let lit := snd (encPair W N) L
  have evaluated := optionMapWithInput (f := fun (p : (Context × Names × Names) × Nat) l =>
    l.eval p.1.2.2.contains) lifted (evalLit_poly.comp (arg.fst'.snd'.snd'.prod lit))
  have yes := optionGetDWithInput evaluated (const false)
  have program := (contains p.snd'.fst' v).ite yes (contains p.snd'.snd' v)
  exact program.of_enc_eq (fun _ => rfl)

theorem lift_poly (k : Nat) : ComputableInPolyTime (fun p : Context × Names => lift k p.1 p.2)
    (encPair X Ns) Ns := by
  let I := encPair X Ns
  let ctx := fst X Ns
  let source := ctx.fst'
  let marked := ctx.snd'.fst'
  let input := source.prod marked
  have copies := copied_poly.comp input
  let P := encPair I Ns
  let x := fst P N
  let v := snd P N
  let roots := (CNF.computableInPolyTime_distinctVars N).comp ((fst I Ns).fst'.fst')
  have keep := bool_and' (bool_not.comp (contains x.fst'.fst'.snd'.fst' v))
    (outsideBit_poly.comp (((x.fst'.fst').prod (x.snd'.prod x.fst'.snd')).prod v))
  have outside := (filterWithInput (test := fun (p : (Context × Names) × Names) v =>
    !p.1.1.2.1.contains v && outsideBit p.1.1 p.2 p.1.2 v) roots keep).comp (id'.prod copies)
  have inside := (insideTruth_poly k).comp (insideRows_poly.comp input)
  exact (listAppend' outside inside).of_enc_eq (fun _ => rfl)

namespace Witness

theorem candidate_poly (k : Nat) : ComputableInPolyTime (candidate k) C Ns := by
  have reduced := ChainMatching.Layout.layout_poly.comp (ChainMatching.Layout.clean_poly.comp
    (CompanionCollapse.collapse_poly.comp (CompanionSquare.contract_poly.comp projectContext_poly)))
  have truth := ChainMatching.candidate_poly.comp reduced
  exact (lift_poly k |>.comp (id'.prod truth) |>.comp (context_poly k)).of_enc_eq (fun _ => rfl)

theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) C (encOption Ns) := by
  let p := candidate_poly k
  let check := modelEval_poly.comp (fst C Ns |>.prod (snd C Ns))
  let choose := check.ite ((optionSome Ns).comp (snd C Ns)) (const none)
  exact (choose.comp (id'.prod p)).of_enc_eq (fun _ => rfl)

theorem through_poly (k : Nat) : ComputableInPolyTime (through k) C (encOption Ns) := by
  induction k with
  | zero => exact (attempt_poly 0).of_enc_eq (fun _ => rfl)
  | succ k ih =>
    have machine := optionElimWithInput (body := fun (_ : CNF Nat) a => some a)
      (attempt_poly (k+1)) ih ((optionSome Ns).comp (snd C Ns))
    exact machine.of_enc_eq (fun f => by cases h : attempt (k+1) f <;> simp [through,h])

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) C (encOption B) := by
  have check := optionIsSome (through_poly k)
  exact (check.ite (const (some true)) (SharedAssembly.run_poly k)).of_enc_eq (fun _ => rfl)

#print axioms candidate_poly
#print axioms run_poly

end Witness
end CanonicalResidual.LocalBinary.SharedAssembly
