import ResidualImplicationIntersectionSweep
import ResidualImplicationIntersectionNative
import ResidualImplicationSweepNative

/-! A uniform polynomial-time implementation of the complete explicit-block sweep. -/
namespace CanonicalResidual.ImplicationIntersection.Sweep

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SharedImplication

private abbrev encState := ImplicationDiscovery.Sweep.encState
private abbrev RectangleQuery := CNF Nat × Block
private abbrev encRectangleQuery := encPair encCNF encBlock
private abbrev CenterChoice := RectangleQuery × Option Nat
private abbrev encCenterChoice := encPair encRectangleQuery (encOption encNat)

set_option maxHeartbeats 600000 in
private theorem runCenter_poly : ComputableInPolyTime (fun p : CenterChoice × Nat =>
    output (plan p.1.1.1 p.1.1.2 p.2)) (encPair encCenterChoice encNat) encCNF := by
  let left := fst encCenterChoice encNat
  let query := (fst encRectangleQuery (encOption encNat)).comp left
  let f := (fst encCNF encBlock).comp query
  let b := (snd encCNF encBlock).comp query
  let z := snd encCenterChoice encNat
  exact (emit_poly.comp (f.prod (b.prod z))).of_enc_eq fun _ => rfl

set_option maxHeartbeats 600000 in
private theorem applyCenter_poly : ComputableInPolyTime
    (fun p : CenterChoice => p.2.map fun z => output (plan p.1.1 p.1.2 z))
    encCenterChoice (encOption encCNF) :=
  optionMapWithInput (encC := encCNF) (f := fun (p : CenterChoice) z => output (plan p.1.1 p.1.2 z))
    (snd encRectangleQuery (encOption encNat)) runCenter_poly

set_option maxHeartbeats 600000 in
private theorem allocate_poly : ComputableInPolyTime
    (fun p : State × Block => (findCenter p.1).map fun z => output (plan p.1.2 p.2 z))
    (encPair encState encBlock) (encOption encCNF) := by
  let state := fst encState encBlock
  let f := (snd encUnary encCNF).comp state
  let b := snd encState encBlock
  let z := findCenter_poly.comp state
  exact (applyCenter_poly.comp ((f.prod b).prod z)).of_enc_eq fun _ => rfl

theorem tryRectangle_poly : ComputableInPolyTime tryRectangle encState (encOption encCNF) := by
  let f := snd encUnary encCNF
  have search : ComputableInPolyTime (fun s : State => find (ImplicationDiscovery.read s.2))
      encState (encOption encBlock) := find_poly.comp' (ImplicationDiscovery.read_poly.comp' f)
  unfold tryRectangle
  exact optionElimWithInput (body := fun s b => (findCenter s).map fun z => output (plan s.2 b z))
    search (const none) allocate_poly

theorem step_poly : ComputableInPolyTime step encState encCNF := by
  let choose := snd encState encCNF
  have previous := JointPhaseSelection.step_poly.comp (snd encUnary encCNF)
  have fallback := optionElimWithInput (body := fun (_ : State) x => x) tryRectangle_poly previous choose
  have run := optionElimWithInput (body := fun (_ : State) x => x)
    ImplicationDiscovery.Sweep.tryGroup_poly fallback choose
  exact run.of_enc_eq fun s => by
    cases old : ImplicationDiscovery.Sweep.tryGroup s <;> cases new : tryRectangle s <;> simp [step,old,new]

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
      have same : stateAt f k = (potential f,(stateAt f k).2) := Prod.ext (state_budget f k) rfl
      rw [state_succ]
      refine ⟨(step_rows (stateAt f k)).trans ih.1,?_⟩
      intro r hr
      change r ∈ step (stateAt f k) at hr
      rw [same] at hr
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

end CanonicalResidual.ImplicationIntersection.Sweep

#print axioms CanonicalResidual.ImplicationIntersection.Sweep.tryRectangle_poly
#print axioms CanonicalResidual.ImplicationIntersection.Sweep.state_storage
#print axioms CanonicalResidual.ImplicationIntersection.Sweep.prepare_poly
