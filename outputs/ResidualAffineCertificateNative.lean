import ResidualAffineCertificate
import ResidualProbeNative

/-! Native multitape costs for clause certification, extraction and Gaussian elimination. -/
namespace CanonicalResidual.AffineCertificate

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encGate := encPair encNat (encPair encNat (encPair encNat encBool))
private abbrev encAt := encPair encCNF encRow

private theorem gateAt_poly : ComputableInPolyTime gateAt encRow encGate := by
  have atSlot (j : Nat) : ComputableInPolyTime (fun r : Clause Nat => r.getD j (0,false)) encRow encLit := by
    rw [show (fun r : Clause Nat => r.getD j (0,false)) = fun r => r[j]?.getD (0,false)
      from funext fun _ => List.getD_eq_getElem?_getD]
    exact listGetDWithInput id' (const j) (0,false)
  have a := atSlot 0
  have b := atSlot 1
  have c := atSlot 2
  have left := bool_xor.comp (a.snd'.prod b.snd')
  exact a.fst'.prod (b.fst'.prod (c.fst'.prod (bool_xor.comp (left.prod c.snd'))))

theorem rows_poly : ComputableInPolyTime rows encGate encCNF := by
  let values := fst encNat (encPair encNat (encPair encNat encBool))
  let rest := snd encNat (encPair encNat (encPair encNat encBool))
  have clause (a b : Bool) (flip : Bool) : ComputableInPolyTime (fun g : Gate =>
      [(g.1,a),(g.2.1,b),(g.2.2.1,if flip then !g.2.2.2 else g.2.2.2)]) encGate encRow := by
    let bit := rest.snd'.snd'
    have changeBit : ComputableInPolyTime (fun g : Gate => if flip then !g.2.2.2 else g.2.2.2) encGate encBool := by
      cases flip
      · exact bit
      · exact bool_not.comp bit
    exact cons' (values.prod (const a)) (cons' (rest.fst'.prod (const b))
      (cons' (rest.snd'.fst'.prod changeBit) (const [])))
  exact cons' (clause true true false)
    (cons' (clause true false true) (cons' (clause false true true)
      (cons' (clause false false false) (const []))))

private theorem equation_poly : ComputableInPolyTime equation encGate (encAffineEquation encNat) := by
  unfold equation
  fun_prop

private theorem covers_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => covers p.1 p.2) encAt encBool := by
  let encSearch := encPair encAt encRow
  let row := (fst encSearch encLit).fst'.snd'
  let lit := snd encSearch encLit
  have sub : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Clause Nat =>
      p.2.all fun l => p.1.2.contains l) encSearch encBool :=
    allWithInput (snd encAt encRow) (PureSweep.contains_poly.comp (row.prod lit))
  exact anyWithInput (fst encCNF encRow) sub

theorem eligible_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => eligible p.1 p.2) encAt encBool := by
  let r := snd encCNF encRow
  have width : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.2.length) encAt encUnary := by fun_prop
  have size : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.2.length == 3) encAt encBool :=
    (decide_eq' width (const (encOut := encUnary) 3)).of_enc_eq fun p => by
      apply congrArg encBool
      by_cases eq : p.2.length = 3 <;> simp [eq]
  have source := rows_poly.comp (gateAt_poly.comp r)
  have check := allWithInput (test := fun (p : CNF Nat × Clause Nat) q => covers p.1 q) source
    (covers_poly.comp ((fst encAt encRow).fst'.prod (snd encAt encRow)))
  exact bool_and' size check

theorem extract_poly : ComputableInPolyTime extract encCNF XORSAT.encoding := by
  have kept : ComputableInPolyTime (fun f : CNF Nat => f.filter (eligible f)) encCNF (encList encRow) :=
    filterWithInput id' eligible_poly
  change ComputableInPolyTime extract encCNF (encList (encAffineEquation encNat))
  exact (map (equation_poly.comp gateAt_poly)).comp kept

theorem reject_poly : ComputableInPolyTime reject encCNF encBool :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp extract_poly)

theorem assumptions_poly : ComputableInPolyTime assumptions encRow encCNF := by
  have flipped : ComputableInPolyTime (fun l : Literal Nat => (l.1,!l.2)) encLit encLit :=
    (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  exact map (cons' flipped (const []))

theorem certifies_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => certifies p.1 p.2)
    encAt encBool :=
  (Probe.scan_poly 2).comp (listAppend' (assumptions_poly.comp (snd encCNF encRow)) (fst encCNF encRow))

theorem rejectWithHints_poly : ComputableInPolyTime rejectWithHints encCNF encBool := by
  have checked : ComputableInPolyTime checkedRows encCNF encCNF :=
    filterWithInput SupportBlindRecovery.recover_poly certifies_poly
  exact reject_poly.comp (listAppend' id' checked)

def rejects (f : CNF Nat) : Bool := if reject f then true else rejectWithHints f

theorem rejects_poly : ComputableInPolyTime rejects encCNF encBool :=
  reject_poly.ite (const true) rejectWithHints_poly

theorem rejects_sound {f : CNF Nat} (found : rejects f = true) : ¬ f.Satisfiable := by
  unfold rejects at found
  split at found
  · exact reject_sound (by assumption)
  · exact rejectWithHints_sound found

def tryAffine (f : CNF Nat) : Option Bool :=
  if rejects f then some false
  else if rejects (TwoLayerRecovery.step f) then some false
  else Probe.tryProbe f

theorem tryAffine_poly : ComputableInPolyTime tryAffine encCNF (encOption encBool) :=
  rejects_poly.ite (const (some false)) ((rejects_poly.comp TwoLayerRecovery.step_poly).ite
    (const (some false)) Probe.tryProbe_poly)

private theorem reject_answer {f : CNF Nat} {b : Bool}
    (no : ¬ f.Satisfiable) (answer : some false = some b) : b = true ↔ f ∈ ThreeSAT := by
  have same : false = b := Option.some.inj answer
  simp [← same,ThreeSAT,no]

theorem tryAffine_sound {f : CNF Nat} {b : Bool} (found : tryAffine f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold tryAffine at found
  split at found
  · exact reject_answer (rejects_sound (by assumption)) found
  · split at found
    · exact reject_answer (fun model => rejects_sound (by assumption : rejects (TwoLayerRecovery.step f) = true)
        ((TwoLayerRecovery.step_sat f).mpr model)) found
    · exact Probe.tryProbe_sound found

def decideWithAffine (k cap : Nat) (f : CNF Nat) : Bool :=
  match tryAffine f with
  | some b => b
  | none => Probe.decideWithProbe k cap f

theorem decideWithAffine_correct (k cap : Nat) (f : CNF Nat) :
    decideWithAffine k cap f = true ↔ f ∈ ThreeSAT := by
  unfold decideWithAffine
  cases h : tryAffine f with
  | none => simpa only [h] using Probe.decideWithProbe_correct k cap f
  | some b => simpa only [h] using tryAffine_sound h

end CanonicalResidual.AffineCertificate

#print axioms CanonicalResidual.AffineCertificate.tryAffine_poly
#print axioms CanonicalResidual.AffineCertificate.decideWithAffine_correct
