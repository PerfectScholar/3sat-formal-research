import ResidualImplicationSweep
import ResidualImplicationDiscoveryNative

/-! Native costs of the automatic scheduler on the binary encoding of the input CNF. -/
namespace CanonicalResidual.ImplicationDiscovery.Sweep

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SharedImplication

abbrev encState := encPair encUnary encCNF

private abbrev CenterChoice := Query × Option Nat
private abbrev encCenterChoice := encPair encQuery (encOption encNat)

set_option maxHeartbeats 600000 in
private theorem runCenter_poly :
    ComputableInPolyTime (fun p : CenterChoice × Nat => output (plan p.1.1 p.2))
      (encPair encCenterChoice encNat) encCNF := by
  let left := fst encCenterChoice encNat
  let query := (fst encQuery (encOption encNat)).comp left
  let center := snd encCenterChoice encNat
  exact (emit_poly.comp (query.prod center)).of_enc_eq fun _ => rfl

set_option maxHeartbeats 600000 in
private theorem applyCenter_poly : ComputableInPolyTime
    (fun p : CenterChoice => p.2.map fun z => output (plan p.1 z))
    encCenterChoice (encOption encCNF) :=
  optionMapWithInput (encC := encCNF) (f := fun (p : CenterChoice) z => output (plan p.1 z))
    (snd encQuery (encOption encNat)) runCenter_poly

set_option maxHeartbeats 600000 in
private theorem allocate_poly : ComputableInPolyTime (fun p : State × Nat =>
    (findCenter p.1).map fun z => output (plan (p.1.2,p.2) z))
    (encPair encState encNat) (encOption encCNF) := by
  let state := fst encState encNat
  let formula := (snd encUnary encCNF).comp state
  let source := snd encState encNat
  let center := findCenter_poly.comp state
  exact (applyCenter_poly.comp ((formula.prod source).prod center)).of_enc_eq fun _ => rfl

theorem tryGroup_poly : ComputableInPolyTime tryGroup encState (encOption encCNF) := by
  have search : ComputableInPolyTime (fun s : State => pick s.2) encState (encOption encNat) :=
    ImplicationDiscovery.pick_poly.comp' (snd encUnary encCNF)
  unfold tryGroup
  exact optionElimWithInput (body := fun s u => (findCenter s).map fun v => output (plan (s.2,u) v))
    search (const none) allocate_poly

theorem step_poly : ComputableInPolyTime step encState encCNF := by
  have run := optionElimWithInput (body := fun (_ : State) g => g)
    tryGroup_poly (JointPhaseSelection.step_poly.comp (snd encUnary encCNF)) (snd encState encCNF)
  exact run.of_enc_eq fun s => by cases hit : tryGroup s <;> simp [step,hit]

theorem advance_poly : ComputableInPolyTime advance encState encState :=
  (fst encUnary encCNF).prod step_poly

theorem state_storage (f : CNF Nat) (k : Nat) :
    (encCNF (stateAt f k).2).length ≤ (encCNF (reserve f)).length ^ 2 := by
  have envelope : (stateAt f k).2.length ≤ (reserve f).length ∧
      ∀ r ∈ (stateAt f k).2, r.Subperm (reserve f).flatten := by
    induction k with
    | zero =>
      change f.length ≤ (reserve f).length ∧ ∀ r ∈ f, r.Subperm (reserve f).flatten
      refine ⟨by simp [reserve],?_⟩
      exact fun r hr => (WidthFreePivot.row_in_flatten (List.mem_append_left _ hr)).subperm
    | succ k ih =>
      have sameBudget : stateAt f k = (potential f,(stateAt f k).2) :=
        Prod.ext (state_budget f k) rfl
      rw [state_succ]
      refine ⟨(step_rows (stateAt f k)).trans ih.1,?_⟩
      intro r hr
      change r ∈ step (stateAt f k) at hr
      rw [sameBudget] at hr
      exact step_ancestry f (stateAt f k).2 ih.2 r hr
  have size := WidthFreePivot.encoding_bound envelope.1 envelope.2
  rw [pow_two]
  exact size.trans (Nat.mul_le_mul_right _
    (length_le_length_encList BatchBinary.encRow (reserve f)))

theorem prepare_poly : ComputableInPolyTime prepare encCNF encCNF := by
  have budget := potential_poly.polyBounded_length
  have storage := reserve_poly.polyBounded_length
  have bound : PolyBounded (fun f => (encCNF f).length) (fun f =>
      2 * (encUnary (potential f)).length + 1 + (encCNF (reserve f)).length ^ 2) := by
    simp only [pow_two]
    exact (((PolyBounded.const 2).mul budget).add (.const 1)).add (storage.mul storage)
  have run := iterate potential_poly (potential_poly.prod id') advance_poly bound (fun f k _ => by
    change (encState (stateAt f k)).length ≤ _
    rw [length_encPair,state_budget]
    have h := state_storage f k
    omega)
  exact (snd encUnary encCNF).comp run

end CanonicalResidual.ImplicationDiscovery.Sweep

#print axioms CanonicalResidual.ImplicationDiscovery.Sweep.tryGroup_poly
#print axioms CanonicalResidual.ImplicationDiscovery.Sweep.state_storage
#print axioms CanonicalResidual.ImplicationDiscovery.Sweep.prepare_poly
