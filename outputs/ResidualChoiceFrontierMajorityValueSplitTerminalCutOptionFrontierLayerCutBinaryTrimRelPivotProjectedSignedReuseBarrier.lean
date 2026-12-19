import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedReuseControls
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedRelativeNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.Reuse

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1050000

private abbrev S := UnitGround.encState
private abbrev Q := encQuery
private abbrev P := encList (encPair encNat (encPair encNat encBool))
private abbrev C := encCNF

def preparedImage (q : Query) : State := UnitGround.prepare (RelativeEntry.request q)

def peeledImage (limit : Nat) (q : Query) : CNF Nat :=
  let s := preparedImage q
  contract (buildPlan s) (formula (RegionPeel.core limit s))

attribute [local irreducible] RegionPeel.core UnitGround.prepare

theorem peeled_sublist (limit : Nat) (q : Query) : (peeledImage limit q).Sublist (RelativeEntry.image q) := by
  let s := preparedImage q
  have sub : Restricts (RegionPeel.core limit s) s :=
    ⟨RegionPeel.core_frame limit s,RegionPeel.core_rows limit s⟩
  have keeps := contract_sublist (buildPlan s) (formula_sublist sub)
  rw [RelativeEntry.image_via_request]
  exact keeps

theorem peeled_width (limit : Nat) (q : Query) : ∀ c ∈ peeledImage limit q,c.length = 3 :=
  fun r seen => (RelativeEntry.image_shape q).2.2 r ((peeled_sublist limit q).subset seen)

theorem peeled_exact (limit : Nat) (q : Query) : (peeledImage limit q).Satisfiable ↔ Pinned q := by
  let s := preparedImage q
  have width : Width s := UnitGround.prepare_width (RelativeEntry.request q)
  have sub : Restricts (RegionPeel.core limit s) s :=
    ⟨RegionPeel.core_frame limit s,RegionPeel.core_rows limit s⟩
  exact (plan_valid_for_restriction width sub).trans
    ((RegionPeel.core_sat limit s).trans
      ((UnitGround.prepare_exact (RelativeEntry.request q)).trans (RelativeEntry.request_exact q)))

theorem peeled_poly (limit : Nat) : ComputableInPolyTime (peeledImage limit) Q C := by
  have prepared : ComputableInPolyTime preparedImage Q S :=
    (UnitGround.prepare_poly.comp RelativeEntry.request_poly).of_enc_eq (fun _ => by unfold preparedImage; rfl)
  have raw : ComputableInPolyTime formula S C :=
    listAppend' (fst C SignedSharing.encForm)
      (flatMapWithInput (snd C SignedSharing.encForm) (Anchors.rowCNF_poly.comp (snd S SignedSharing.encTriple)))
  have compiled := contract_poly.comp (buildPlan_poly.prod (raw.comp (RegionPeel.core_poly limit)))
  exact (compiled.comp prepared).of_enc_eq (fun _ => rfl)

theorem run_characterization (limit : Nat) (q : Query) :
    run limit (preparedImage q) = if peeledImage limit q = [] then some true else none := by
  have first : result (buildPlan (preparedImage q)) (preparedImage q) = none :=
    RelativeEntry.attempt_misses_image q
  unfold run withPlan
  rw [first]
  change TwoTerminal.finishBinary (peeledImage limit q) = _
  cases h : peeledImage limit q with
  | nil => decide +kernel
  | cons c cs =>
    have sz := peeled_width limit q c (by rw [h]; exact List.mem_cons_self)
    change (if (c::cs).all (fun r => Decidable.decide (r.length ≤ 2)) then
      some (TwoSAT.solve (c::cs)) else none) = _
    have no : ¬ c.length ≤ 2 := by omega
    simp [no]

theorem rejects_to_fallback (limit : Nat) {q : Query} (bad : ¬ Pinned q) :
    run limit (preparedImage q) = none := by
  have nonempty : peeledImage limit q ≠ [] := by
    intro empty
    apply bad
    apply (peeled_exact limit q).mp
    rw [empty]
    exact ⟨fun _ => false,rfl⟩
  simp [run_characterization,nonempty]

def PeeledProblem (limit : Nat) : Set (CNF Nat) :=
  {f | (∃ q,peeledImage limit q = f) ∧ f.Satisfiable}

theorem peeled_npHard (limit : Nat) : NPHard C (PeeledProblem limit) := by
  apply pinned_npHard.trans
  refine ⟨peeledImage limit,peeled_poly limit,fun q => ?_⟩
  change Pinned q ↔ (∃ r,peeledImage limit r = peeledImage limit q) ∧ (peeledImage limit q).Satisfiable
  exact ((peeled_exact limit q).symm.trans (and_iff_right ⟨q,rfl⟩).symm)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.Reuse
