import ResidualProbeTrace
import ResidualTwoLayerNative

/-! Multitape implementation of complete bounded-depth unit refutation. -/
namespace CanonicalResidual.Probe

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encAt := encPair encCNF encNat
private abbrev encInput := encPair encCNF encLit

private theorem restrict_poly :
    ComputableInPolyTime (fun p : CNF Nat × Literal Nat => p.1.restrict p.2.1 p.2.2) encInput encCNF := by
  unfold CNF.restrict
  fun_prop

theorem restrictAt_poly (b : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => p.1.restrict p.2 b) encAt encCNF :=
  restrict_poly.comp ((fst encCNF encNat).prod ((snd encCNF encNat).prod (const b)))

theorem restrict_size (f : CNF Nat) (v : Nat) (b : Bool) :
    (encCNF (f.restrict v b)).length ≤ (encCNF f).length :=
  (length_encList_map_le _ _ fun _ _ =>
    length_encList_sublist _ List.filter_sublist).trans
    (length_encList_sublist _ List.filter_sublist)

private theorem firstUnit_eq (f : CNF Nat) :
    ((f.filter fun r => r.length == 1).headD []).head? = f.findUnit? := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | nil => simpa [CNF.findUnit?,Clause.unit?,List.findSome?_cons] using ih
    | cons l tail =>
      cases tail with
      | nil => rfl
      | cons l' tail' => simpa [CNF.findUnit?,Clause.unit?,List.findSome?_cons] using ih

theorem findUnit_poly : ComputableInPolyTime (CNF.findUnit? (V := Nat)) encCNF (encOption encLit) := by
  have width : ComputableInPolyTime (fun r : Clause Nat => r.length) encRow encUnary := by fun_prop
  have unit : ComputableInPolyTime (fun r : Clause Nat => r.length == 1) encRow encBool :=
    (decide_eq' width (const (encOut := encUnary) 1)).of_enc_eq (fun r =>
      congrArg encBool (by by_cases one : r.length = 1 <;> simp [one]))
  have candidates := filter unit
  have head := (ComputableInPolyTime.head? encLit).comp
    (listHeadDWithInput candidates (const ([] : Clause Nat)))
  exact head.of_enc_eq (fun f => congrArg _ (firstUnit_eq f).symm)

private theorem unitStep_poly : ComputableInPolyTime (CNF.unitPropagateStep (V := Nat)) encCNF encCNF := by
  have h := optionElimWithInput
    (body := fun (f : CNF Nat) (l : Literal Nat) => f.restrict l.1 l.2) findUnit_poly id' restrict_poly
  apply h.of_enc_eq
  intro f
  cases found : f.findUnit? <;> simp [CNF.unitPropagateStep,found]

private theorem unitStep_size (f : CNF Nat) :
    (encCNF f.unitPropagateStep).length ≤ (encCNF f).length := by
  cases h : f.findUnit? with
  | none => rw [CNF.unitPropagateStep_of_none h]
  | some l => rw [CNF.unitPropagateStep_of_some h]; exact restrict_size f l.1 l.2

private theorem unit_iterate (fuel : Nat) (f : CNF Nat) :
    (CNF.unitPropagateWithTrailAux fuel f).2 = CNF.unitPropagateStep^[fuel] f := by
  induction fuel generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases found : f.findUnit? with
    | none =>
      rw [CNF.unitPropagateStep_of_none found]
      have fixed (t : Nat) : CNF.unitPropagateStep^[t] f = f := by
        induction t with
        | zero => rfl
        | succ t ih => rw [Function.iterate_succ_apply,CNF.unitPropagateStep_of_none found,ih]
      simp [CNF.unitPropagateWithTrailAux,found,fixed]
    | some l =>
      rw [CNF.unitPropagateStep_of_some found]
      simpa only [CNF.unitPropagateWithTrailAux,found] using ih (f.restrict l.1 l.2)

theorem unit_poly : ComputableInPolyTime (CNF.unitPropagate (V := Nat)) encCNF encCNF := by
  have fuel : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF encUnary := by fun_prop
  have run := (iterate_spec fuel id' unitStep_poly
    (fun (f : CNF Nat) _ s => (encCNF s).length ≤ (encCNF f).length)
    (fun _ => le_rfl) (fun _ _ s _ hs => (unitStep_size s).trans hs)
    (size := fun f => (encCNF f).length) PolyBounded.self (fun _ _ _ _ h => h)).1
  exact run.of_enc_eq (fun f => congrArg encCNF (unit_iterate f.length f))

theorem emptyRow_poly : ComputableInPolyTime emptyRow encCNF encBool := by
  have width : ComputableInPolyTime (fun r : Clause Nat => r.length) encRow encUnary := by fun_prop
  have test : ComputableInPolyTime (List.isEmpty (α := Literal Nat)) encRow encBool :=
    (decide_eq' width (const (encOut := encUnary) 0)).of_enc_eq (fun r => by cases r <;> rfl)
  exact anyWithInput id' (test.comp (snd encCNF encRow))

theorem scan_poly (d : Nat) : ComputableInPolyTime (scan d) encCNF encBool := by
  induction d with
  | zero => exact emptyRow_poly.comp unit_poly
  | succ d ih =>
    have branch := bool_and' (ih.comp (restrictAt_poly false)) (ih.comp (restrictAt_poly true))
    have splits := anyWithInput (test := fun (g : CNF Nat) v =>
      scan d (g.restrict v false) && scan d (g.restrict v true))
      (CNF.computableInPolyTime_distinctVars encNat) branch
    exact (bool_or.comp (emptyRow_poly.prod splits)).comp unit_poly

def tryProbe (f : CNF Nat) : Option Bool :=
  if scan 4 (TwoLayerRecovery.step f) then some false else TwoLayerRecovery.tryBoth f

theorem tryProbe_poly : ComputableInPolyTime tryProbe encCNF (encOption encBool) :=
  ((scan_poly 4).comp TwoLayerRecovery.step_poly).ite (const (some false)) TwoLayerRecovery.tryBoth_poly

theorem tryProbe_sound {f : CNF Nat} {b : Bool} (found : tryProbe f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold tryProbe at found
  split at found
  · have no := scan_sound (by assumption : scan 4 (TwoLayerRecovery.step f) = true)
    have b0 : false = b := Option.some.inj found
    have sat : ¬ f.Satisfiable := fun has => no ((TwoLayerRecovery.step_sat f).mpr has)
    simp [← b0,ThreeSAT,sat]
  · exact TwoLayerRecovery.tryBoth_sound found

def decideWithProbe (k cap : Nat) (f : CNF Nat) : Bool :=
  match tryProbe f with
  | some b => b
  | none => TwoLayerRecovery.decideWithBoth k cap f

theorem decideWithProbe_correct (k cap : Nat) (f : CNF Nat) :
    decideWithProbe k cap f = true ↔ f ∈ ThreeSAT := by
  unfold decideWithProbe
  cases h : tryProbe f with
  | none => simpa only [h] using TwoLayerRecovery.decideWithBoth_correct k cap f
  | some b => simpa only [h] using tryProbe_sound h

end CanonicalResidual.Probe

#print axioms CanonicalResidual.Probe.scan_poly
#print axioms CanonicalResidual.Probe.tryProbe_poly
#print axioms CanonicalResidual.Probe.decideWithProbe_correct
