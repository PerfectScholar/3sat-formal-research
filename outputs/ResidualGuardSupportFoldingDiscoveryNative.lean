import ResidualGuardSupportFoldingDiscovery
import NativeReducerCombinators

namespace CanonicalResidual.GuardSupport.Folding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev Signal := Literal Nat
private abbrev encSignal := encPair encNat encBool
private abbrev encEnds := encPair encSignal encSignal
private abbrev encEdges := encList encEnds
private abbrev encPivot := encPair encSignal encEnds

private def namesWithFirst (xs : List Signal) (a : Signal) : Option (Signal × Signal) :=
  match xs.find? (fun b => !decide (b = a)) with
  | none => none
  | some b => if xs.all (endTest a b) then some (a,b) else none

private theorem endTest_poly : ComputableInPolyTime (fun q : (Signal × Signal) × Signal => endTest q.1.1 q.1.2 q.2)
    (encPair encEnds encSignal) encBool := by
  let ends := fst encEnds encSignal
  let x := snd encEnds encSignal
  exact bool_or' (decide_eq' x ends.fst') (decide_eq' x ends.snd')

set_option maxHeartbeats 900000 in
private theorem namesWithFirst_poly : ComputableInPolyTime (fun q : List Signal × Signal => namesWithFirst q.1 q.2)
    (encPair encPorts encSignal) (encOption encEnds) := by
  let ctx := encPair encPorts encSignal
  let q := fst ctx encSignal
  let b := snd ctx encSignal
  have different : ComputableInPolyTime (fun p : (List Signal × Signal) × Signal => !decide (p.2 = p.1.2))
      (encPair ctx encSignal) encBool := bool_not.comp (decide_eq' b q.snd')
  have locate := findWithInput (test := fun (p : List Signal × Signal) x => !decide (x = p.2))
    (fst encPorts encSignal) different
  let before := fst (encPair ctx encSignal) encSignal
  let x := snd (encPair ctx encSignal) encSignal
  have branch := allWithInput (test := fun (p : (List Signal × Signal) × Signal) x => endTest p.1.2 p.2 x)
    ((fst encPorts encSignal).comp q) (endTest_poly.comp ((before.fst'.snd'.prod before.snd').prod x))
  have out := (optionSome encEnds).comp (q.snd'.prod b)
  have picked := branch.ite out (const none)
  have run := optionElimWithInput (body := fun (p : List Signal × Signal) x =>
      if p.1.all (endTest p.2 x) then some (p.2,x) else none) locate (const none) picked
  exact run.of_enc_eq (fun p => by cases h : p.1.find? (fun b => !decide (b = p.2)) <;> simp [namesWithFirst,h])

theorem twoNames_poly : ComputableInPolyTime (twoNames (α := Signal)) encPorts (encOption encEnds) := by
  have run := optionElimWithInput (body := fun (r : List Signal) a => namesWithFirst r a)
    (ComputableInPolyTime.head? encSignal) (const none) namesWithFirst_poly
  exact run.of_enc_eq (fun xs => by
    cases xs with
    | nil => rfl
    | cons a rest =>
      apply congrArg (encOption encEnds)
      change twoNames (a::rest) = namesWithFirst (a::rest) a
      have locate : (a::rest).find? (fun b => !decide (b = a)) = rest.find? (fun b => !decide (b = a)) := by
        rw [List.find?_cons]
        simp
      have checks (b : Signal) : (a::rest).all (endTest a b) = rest.all (endTest a b) := by
        have head : endTest a b a = true := by simp [endTest]
        rw [List.all_cons,head,Bool.true_and]
      rw [namesWithFirst,locate,twoNames]
      cases rest.find? (fun b => !decide (b = a)) with
      | none => rfl
      | some b =>
        change (if rest.all (endTest a b) then some (a,b) else none) =
          if (a::rest).all (endTest a b) then some (a,b) else none
        rw [checks])

theorem binaryRows_poly : ComputableInPolyTime (binaryRows (α := Signal)) encCNF encEdges := by
  have run := optionElimWithInput (body := fun (_ : Clause Nat) p => [p]) twoNames_poly
    (const ([] : List (Signal × Signal))) (cons' (snd encPorts encEnds) (const []))
  have row : ComputableInPolyTime (fun r : Clause Nat => (twoNames r).toList) encPorts encEdges :=
    run.of_enc_eq (fun r => by cases twoNames r <;> rfl)
  exact flatMapWithInput (f := fun (_ : CNF Nat) r => (twoNames r).toList) id'
    (row.comp (snd encCNF encPorts))

private theorem otherEnd_poly : ComputableInPolyTime (fun q : Signal × (Signal × Signal) => otherEnd q.1 q.2)
    (encPair encSignal encEnds) encPorts := by
  let v := fst encSignal encEnds
  let pair := snd encSignal encEnds
  have run := (decide_eq' v pair.fst').ite
    (cons' pair.snd' (const (encOut := encPorts) [])) ((decide_eq' v pair.snd').ite (cons' pair.fst' (const [])) (const []))
  exact run.of_enc_eq (fun _ => by simp [otherEnd])

theorem incident_poly : ComputableInPolyTime (fun q : List (Signal × Signal) × Signal => incident q.1 q.2)
    (encPair encEdges encSignal) encPorts := by
  let ctx := encPair encEdges encSignal
  exact flatMapWithInput (f := fun (q : List (Signal × Signal) × Signal) x => otherEnd q.2 x)
    (fst encEdges encSignal) (otherEnd_poly.comp ((fst ctx encEnds).snd'.prod (snd ctx encEnds)))

private theorem orient_poly : ComputableInPolyTime (fun q : List Signal × (Signal × Signal) => orient q.1 q.2)
    (encPair encPorts encEnds) encEnds := by
  let ctx := encPair encPorts encEnds
  let src := fst ctx encSignal
  let x := snd ctx encSignal
  let ends := src.snd'
  have first := findWithInput (test := fun (p : List Signal × (Signal × Signal)) x => endTest p.2.1 p.2.2 x)
    (fst encPorts encEnds) (endTest_poly.comp (ends.prod x))
  have swap := (decide_eq' x ends.snd').ite (ends.snd'.prod ends.fst') ends
  have branch : ComputableInPolyTime (fun p : (List Signal × (Signal × Signal)) × Signal =>
      if p.2 = p.1.2.2 then (p.1.2.2,p.1.2.1) else p.1.2) (encPair ctx encSignal) encEnds :=
    swap.of_enc_eq (fun _ => by simp)
  have run := optionElimWithInput (body := fun (q : List Signal × (Signal × Signal)) x =>
      if x = q.2.2 then (q.2.2,q.2.1) else q.2) first (snd encPorts encEnds) branch
  exact run.of_enc_eq (fun p => by cases h : p.1.find? (endTest p.2.1 p.2.2) <;> simp [orient,h])

private abbrev Probe := CNF Nat × List Signal × List (Signal × Signal)
private abbrev encProbe := encPair encCNF (encPair encPorts encEdges)
private abbrev encProbeName := encPair encProbe encSignal
private abbrev encCheck := encPair encCNF encPivot

private theorem inspect_poly
    (validate : ComputableInPolyTime (fun q : CNF Nat × Pivot Signal => admissible q.1 q.2) encCheck encBool) :
    ComputableInPolyTime (fun r : Probe × Signal => inspectCenter r.1.1 r.1.2.1 r.1.2.2 r.2)
      encProbeName (encOption encPivot) := by
  let r := fst encProbe encSignal
  let v := snd encProbe encSignal
  have around := twoNames_poly.comp (incident_poly.comp (r.snd'.snd'.prod v))
  let q := fst encProbeName encEnds
  let p := snd encProbeName encEnds
  have check := q.fst'.fst'.prod (q.snd'.prod (orient_poly.comp (q.fst'.snd'.fst'.prod p)))
  have valid := (validate.comp check).ite ((optionSome encPivot).comp check.snd') (const none)
  have run := optionElimWithInput (body := fun (q : Probe × Signal) p =>
      let t := (q.2,orient q.1.2.1 p)
      if admissible q.1.1 t then some t else none) around (const none) valid
  exact run.of_enc_eq (fun q => by cases h : twoNames (incident q.1.2.2 q.2) <;> simp [inspectCenter,h])

theorem chooseDirect_poly
    (validate : ComputableInPolyTime (fun q : CNF Nat × Pivot Signal => admissible q.1 q.2) encCheck encBool) :
    ComputableInPolyTime (chooseDirect (α := Signal)) encCNF (encOption encPivot) := by
  have locate := findWithInput (test := fun (q : Probe) v => (inspectCenter q.1 q.2.1 q.2.2 v).isSome)
    (snd encCNF (encPair encPorts encEdges)).fst' (optionIsSome (inspect_poly validate))
  have search := optionElimWithInput (body := fun (q : Probe) v => inspectCenter q.1 q.2.1 q.2.2 v)
    locate (const none) (inspect_poly validate)
  have prepare := (id' (encIn := encCNF)).prod ((flatten encSignal).prod binaryRows_poly)
  exact (search.comp prepare).of_enc_eq (fun f => by
    unfold chooseDirect
    cases h : f.flatten.find? (fun v => (inspectCenter f f.flatten (binaryRows f) v).isSome) <;>
      simp [Function.comp_apply,h])

end CanonicalResidual.GuardSupport.Folding

#print axioms CanonicalResidual.GuardSupport.Folding.chooseDirect_poly
