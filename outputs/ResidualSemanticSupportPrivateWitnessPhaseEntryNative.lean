import ResidualSemanticSupportPrivateWitnessPhaseEntry
import ResidualSemanticSupportPrivateWitnessPhasesNative
import ResidualSemanticSupportPrivateWitnessNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows outsideRows)
open PairProjectionSupport (lists_poly)
open IncidenceSaturated.Relative.Rounds (normalize_poly)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff width_poly)
open WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan.JointClosure
  (attemptFinish attempt_finish_exact attempt_finish_poly)

set_option maxHeartbeats 1850000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Reg := encPair Ns Ns
private abbrev Q := encPair C Reg
private abbrev Found := encOption Ns
private abbrev Memo := encList (encPair C Found)
private abbrev ProfileCode := encPair Q Memo

private theorem ports_poly : ComputableInPolyTime (fun p : Names × Names => ports p.1 p.2)
    (encPair Ns Ns) Ns :=
  filterWithInput (test := fun (p : Names × Names) v => p.2.contains v) (fst Ns Ns)
    (contains (fst Reg N).snd' (snd Reg N))

attribute [local irreducible] ports in
theorem borders_poly : ComputableInPolyTime borders C (encList Ns) := by
  have names := CNF.computableInPolyTime_distinctVars N
  let keys := (lists_poly N 3).comp names
  have canon : ComputableInPolyTime (fun p : CNF Nat × Names => ports p.1.distinctVars p.2) (encPair C Ns) Ns :=
    ports_poly.comp ((names.comp (fst C Ns)).prod (snd C Ns))
  unfold borders
  exact (AutarkyProfile.dedup_poly Ns).comp
    (mapWithInput (f := fun (f : CNF Nat) (v : Names) => ports f.distinctVars v) keys canon)

attribute [local irreducible] flood in
private theorem at_border_poly (k : Nat) : ComputableInPolyTime
    (fun p : CNF Nat × Names => atBorder k p.1 p.2) (encPair C Ns) (encList Reg) := by
  let q := fst (encPair C Ns) N
  let seed := q.fst'.prod (q.snd'.prod (snd (encPair C Ns) N))
  let viewed := q.snd'.prod ((PrivateWitness.flood_poly k).comp seed)
  unfold atBorder
  exact mapWithInput (f := fun (p : CNF Nat × Names) v => (p.2,flood k p.1 p.2 v))
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C Ns)) viewed

attribute [local irreducible] borders atBorder in
theorem candidates_poly (k : Nat) : ComputableInPolyTime (candidates k) C (encList Reg) := by
  unfold candidates
  exact (AutarkyProfile.dedup_poly Reg).comp
    (flatMapWithInput (f := atBorder k) borders_poly (at_border_poly k))

attribute [local irreducible] candidates layout in
theorem first_poly (k : Nat) : ComputableInPolyTime (first k) C (encOption Reg) := by
  unfold first
  exact findWithInput (test := fun f r => layout k f r.1 r.2) (candidates_poly k) (PrivateWitness.layout_poly k)

private theorem use_inside_poly :
    ComputableInPolyTime (fun q : TableInput => (q.1,q.2.2)) Q (encPair C Ns) :=
  (fst C Reg).prod (snd C Reg).snd'

private theorem body_poly : ComputableInPolyTime (fun q : TableInput => (localRows q.1 q.2.2,q.2)) Q Q :=
  (TwoTerminal.localRows_poly.comp use_inside_poly).prod (snd C Reg)

attribute [local irreducible] inspect summary outsideRows in
theorem certify_poly (k : Nat) : ComputableInPolyTime (fun q : TableInput => certify k q.1 q.2)
    Q (encPair C ProfileCode) := by
  let inspectOne := (inspect_poly k).comp body_poly
  let context := encPair Q ProfileCode
  let outside := TwoTerminal.outsideRows_poly.comp (use_inside_poly.comp (fst Q ProfileCode))
  let report := summary_poly.comp (snd Q ProfileCode)
  have output := (listAppend' outside report).prod (snd Q ProfileCode)
  unfold certify
  exact output.comp (id'.prod inspectOne)

private theorem replace_poly (k : Nat) : ComputableInPolyTime (fun q : TableInput => replace k q.1 q.2) Q C :=
  (fst C ProfileCode).comp (certify_poly k)

attribute [local irreducible] IncidenceSaturated.Relative.Rounds.normalize first replace in
theorem step_poly (k : Nat) : ComputableInPolyTime (step k) C C := by
  let clean := normalize_poly.comp (replace_poly k)
  have run := optionElimWithInput (body := fun (f : CNF Nat) q => IncidenceSaturated.Relative.Rounds.normalize (replace k f q))
    (first_poly k) id' clean
  unfold step
  exact width_poly.ite run id'

def phaseAttempt (k : Nat) (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then attemptFinish (step k f) else some false

theorem phase_attempt_exact {k : Nat} {f : CNF Nat} {b : Bool}
    (hit : phaseAttempt k f = some b) : b = true ↔ f ∈ ThreeSAT := by
  by_cases narrow : NAE.SharedSelectors.widthCheck f = true
  · rw [phaseAttempt,ite_eq_left narrow] at hit
    have before := (width_iff _).mp narrow
    have after : ∀ r ∈ step k f,r.length ≤ 3 := by
      rcases (step_shape k f).2 with same | h
      · rwa [same]
      · exact h.2
    exact (attempt_finish_exact hit).trans
      ((and_iff_right after).trans ((step_sat k f).trans (and_iff_right before).symm))
  · rw [phaseAttempt,ite_eq_right narrow] at hit
    cases Option.some.inj hit
    exact ⟨fun no => Bool.noConfusion no,fun yes => (narrow ((width_iff _).mpr yes.1)).elim⟩

attribute [local irreducible] attemptFinish step in
theorem phase_attempt_poly (k : Nat) : ComputableInPolyTime (phaseAttempt k) C (encOption B) := by
  unfold phaseAttempt
  exact width_poly.ite
    (ComputableInPolyTime.comp (f := attemptFinish) (g := step k) attempt_finish_poly (step_poly k))
    (const (some false))

def attempt (k : Nat) (f : CNF Nat) : Option Bool :=
  (PrivateWitness.attempt 3 k f).orElse (fun _ => phaseAttempt k f)

theorem attempt_exact {k : Nat} {f : CNF Nat} {b : Bool}
    (hit : attempt k f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases prior : PrivateWitness.attempt 3 k f with
  | none => exact phase_attempt_exact (by simpa [attempt,prior] using hit)
  | some r => exact PrivateWitness.attempt_exact (prior.trans (by simpa [attempt,prior] using hit))

theorem attempt_preserves {k : Nat} {f : CNF Nat} {b : Bool}
    (old : PrivateWitness.attempt 3 k f = some b) : attempt k f = some b := by
  simp [attempt,old]

attribute [local irreducible] PrivateWitness.attempt phaseAttempt in
theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) C (encOption B) := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) v => some v)
    (PrivateWitness.attempt_poly 3 k) (phase_attempt_poly k) ((optionSome B).comp (snd C B))
  apply run.of_enc_eq
  intro f
  cases h : PrivateWitness.attempt 3 k f <;> simp [attempt,h]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases
