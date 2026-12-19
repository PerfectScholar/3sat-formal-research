import ResidualSemanticSupportPrivateWitnessLargeEntryNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Large

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff width_poly)
open WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan.JointClosure
  (attemptFinish attempt_finish_exact attempt_finish_poly)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

theorem reduce_width {k : Nat} {f g : CNF Nat} {p : Profile} (hit : reduce k f = some (g,p))
    (old : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ g,r.length ≤ 3 := by
  obtain ⟨t,found,same⟩ := Option.map_eq_some_iff.mp hit
  cases same
  obtain ⟨q,offered,valid,stored⟩ := explore_found found
  have equal : writeBack f p = replace f.distinctVars.length f q := by
    unfold writeBack replace
    rw [make_input stored,summary_reuses stored (layout_exact.mp valid).2.1]
  rw [equal]
  exact replace_width (candidates_shape offered).1 old

theorem reduce_sat {k : Nat} {f g : CNF Nat} {p : Profile} (hit : reduce k f = some (g,p)) :
    g.Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨w,_,full⟩ := (reduce_exact hit a).mp model
    exact ⟨w,full⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(reduce_exact hit a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

def phaseTry (k : Nat) (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then (reduce k f).bind (fun p => attemptFinish p.1)
  else some false

theorem phase_try_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : phaseTry k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  by_cases narrow : NAE.SharedSelectors.widthCheck f = true
  · rw [phaseTry,ite_eq_left narrow] at hit
    obtain ⟨⟨g,p⟩,found,done⟩ := Option.bind_eq_some_iff.mp hit
    have before := (width_iff _).mp narrow
    have after := reduce_width found before
    exact (attempt_finish_exact done).trans
      ((and_iff_right after).trans ((reduce_sat found).trans (and_iff_right before).symm))
  · rw [phaseTry,ite_eq_right narrow] at hit
    cases Option.some.inj hit
    exact ⟨fun no => Bool.noConfusion no,fun yes => (narrow ((width_iff _).mpr yes.1)).elim⟩

private abbrev C := encCNF
private abbrev B := encBool
private abbrev Ns := encList encNat
private abbrev Q := encPair C (encPair Ns Ns)
private abbrev ProfileCode := encPair Q (encList (encPair C (encOption Ns)))

attribute [local irreducible] reduce attemptFinish in
theorem phase_try_poly (k : Nat) : ComputableInPolyTime (phaseTry k) C (encOption B) := by
  let Answer := encPair C ProfileCode
  have finish := attempt_finish_poly.comp (snd C Answer).fst'
  have branch := optionElimWithInput
    (body := fun (_ : CNF Nat) (p : CNF Nat × Profile) => attemptFinish p.1)
    (reduce_poly k) (const none) finish
  apply (width_poly.ite branch (const (some false))).of_enc_eq
  intro f
  by_cases narrow : NAE.SharedSelectors.widthCheck f = true
  · rw [phaseTry,ite_eq_left narrow]
    cases reduce k f <;> simp [narrow]
  · simp [phaseTry,narrow]

def attempt (k : Nat) (f : CNF Nat) : Option Bool :=
  (Phases.attempt k f).orElse (fun _ => phaseTry k f)

theorem attempt_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : attempt k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases prior : Phases.attempt k f with
  | none => exact phase_try_exact (by simpa [attempt,prior] using hit)
  | some r => exact Phases.attempt_exact (prior.trans (by simpa [attempt,prior] using hit))

theorem attempt_preserves {k : Nat} {f : CNF Nat} {b : Bool} (old : Phases.attempt k f = some b) :
    attempt k f = some b := by
  simp [attempt,old]

attribute [local irreducible] Phases.attempt phaseTry in
theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) C (encOption B) := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) v => some v)
    (Phases.attempt_poly k) (phase_try_poly k) ((optionSome B).comp (snd C B))
  apply run.of_enc_eq
  intro f
  cases h : Phases.attempt k f <;> simp [attempt,h]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Large
