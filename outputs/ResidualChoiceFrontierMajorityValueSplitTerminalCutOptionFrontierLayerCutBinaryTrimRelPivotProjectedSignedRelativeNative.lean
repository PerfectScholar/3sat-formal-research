import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedRelativeTernary

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.RelativeEntry

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedSharing (Form encForm)

set_option maxHeartbeats 1450000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev T := encPair N E
private abbrev Q := encQuery

theorem encode_poly : ComputableInPolyTime encode Q Q := by
  let payload := padded_poly.comp IncidentEquality.LinearImage.transform_poly
  let ends := payload.snd'
  let positive := (const (encOut := N) 7).prod ends
  let negative := (const (encOut := N) 15).prod ends
  let rows := cons' negative (cons' positive (const (encOut := encForm) ([] : Form)))
  exact (listAppend' payload.fst' rows).prod (const (encOut := E) (7,15))

theorem encode_size (q : Query) : (encode q).1.length = 22*(19*q.1.length+2)+2 := by
  have equal : (encode q).1.length = (Reachable.image q).1.length := by
    change ((Reachable.payload q).1 ++ added q).length =
      ((Reachable.payload q).1 ++ Reachable.fixingRows q).length
    simp [added,Reachable.fixingRows]
  exact equal.trans (Reachable.image_size q)

private theorem row_with_forced_name {s : State} {x : Nat} {t : SignedSharing.Triple}
    (learned : (x,true) ∈ UnitGround.learn s.1) (atX : x ∈ Pivot.rowNames t) :
    t ∉ (UnitGround.normalize s).2 := by
  have touched : UnitGround.touched (UnitGround.learn s.1) t = true :=
    List.any_eq_true.mpr ⟨x,atX,by simp [learned]⟩
  change t ∉ s.2.filter (fun r => !(UnitGround.touched (UnitGround.learn s.1) r))
  intro kept
  have decision := (List.mem_filter.mp kept).2
  simp [touched] at decision

attribute [local irreducible] Projected.core in
theorem relative_pin_preserves_marker {q : Query} (apart : q.2.1 ≠ q.2.2) :
    Reachable.firstCycleRow q ∉ (UnitGround.prepare (Reachable.image q)).2 ∧
      Reachable.firstCycleRow q ∈ (prepared q).2 := by
  let prior := (Projected.normalize (Reachable.image q)).1
  have width : Width prior := core_width (initial_width (Reachable.image q))
  have pin {a : Nat → Bool} (live : prior.1.eval a = true) : a (high q) = true :=
    (mixedPins_eval.mp (((Reachable.normalized_shape apart).2 a).mp live)).1
  have var : high q ∈ prior.1.vars := by
    by_contra missing
    obtain ⟨a,live⟩ := Reachable.normalized_board_sat apart
    have same : prior.1.eval (Function.update a (high q) false) = prior.1.eval a := by
      apply CNF.eval_congr
      intro v used
      have other : v ≠ high q := fun eq => missing (eq ▸ used)
      exact Function.update_of_ne other false a
    have impossible := pin (same.trans live)
    simp at impossible
  have learned : (high q,true) ∈ UnitGround.learn prior.1 :=
    (UnitGround.learn_exact width _).mpr ⟨var,fun _ live => pin live⟩
  refine ⟨row_with_forced_name (s := prior) learned ?_,?_⟩
  · change (Reachable.firstCycleRow q).1 ∈ Pivot.rowNames (Reachable.firstCycleRow q)
    simp [Pivot.rowNames]
  · rw [(prepared_shape apart).1]
    exact Reachable.first_cycle_stays q

private theorem distinct_poly : ComputableInPolyTime Reachable.distinctInput Q Q := by
  let pins := snd encForm E
  let fallback := Reachable.distinctInput (([],0,0) : Query)
  exact ((beq pins.fst' pins.snd').ite (const (encOut := Q) fallback) id').of_enc_eq
    (fun q => by by_cases same : q.2.1 = q.2.2 <;> simp [Reachable.distinctInput,same,fallback])

def request (q : Query) : Query := encode (Reachable.distinctInput q)

def image (q : Query) : CNF Nat := reduce (prepared (Reachable.distinctInput q))

attribute [local irreducible] reduce UnitGround.prepare

theorem image_via_request (q : Query) : image q = reduce (UnitGround.prepare (request q)) := by
  unfold image prepared request
  rfl

theorem request_exact (q : Query) : Pinned (request q) ↔ Pinned q :=
  (encode_exact (Reachable.distinctInput_apart q)).trans (Reachable.distinctInput_exact q)

theorem image_exact (q : Query) : (image q).Satisfiable ↔ Pinned q := by
  rw [image_via_request]
  have before := reduce_sat (UnitGround.prepare_width (request q))
  exact before.trans ((UnitGround.prepare_exact (request q)).trans (request_exact q))

theorem image_shape (q : Query) :
    Board.normalized (UnitGround.prepare (request q)) = [] ∧ image q ≠ [] ∧
      ∀ r ∈ image q,r.length = 3 := by
  have apart := Reachable.distinctInput_apart q
  refine ⟨?_,output_nonempty apart,output_only_ternary apart⟩
  change Board.normalized (prepared (Reachable.distinctInput q)) = []
  exact signed_board_empty apart

theorem attempt_misses_image (q : Query) : attempt (request q) = none :=
  misses_ternary (Reachable.distinctInput_apart q)

theorem request_poly : ComputableInPolyTime request Q Q := encode_poly.comp distinct_poly

theorem image_poly : ComputableInPolyTime image Q encCNF := by
  have rewrites : image = reduce ∘ UnitGround.prepare ∘ request := by
    funext q
    exact image_via_request q
  rw [rewrites]
  exact reduce_poly.comp (UnitGround.prepare_poly.comp request_poly)

def IsImage (f : CNF Nat) : Prop := ∃ q,image q = f

def ImageProblem : Set (CNF Nat) := {f | IsImage f ∧ f.Satisfiable}

theorem image_reduction : PolyTimeReducible Q encCNF PinnedProblem ImageProblem :=
  ⟨image,image_poly,fun q => by
    change Pinned q ↔ IsImage (image q) ∧ (image q).Satisfiable
    exact (image_exact q).symm.trans (and_iff_right ⟨q,rfl⟩).symm⟩

theorem image_npHard : NPHard encCNF ImageProblem := pinned_npHard.trans image_reduction

theorem P_eq_NP_of_image_solver (solver : CNF Nat → Bool)
    (native : ComputableInPolyTime solver encCNF B)
    (correct : ∀ f,IsImage f → (solver f = true ↔ f.Satisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_pinned_solver (solver ∘ image) (native.comp image_poly)
    (fun q => (correct _ ⟨q,rfl⟩).trans (image_exact q)) enc

theorem control_pair :
    ¬ (image HardImage.Controls.negative).Satisfiable ∧
      (image HardImage.Controls.positive).Satisfiable ∧
      attempt (request HardImage.Controls.negative) = none ∧
      attempt (request HardImage.Controls.positive) = none := by
  obtain ⟨no,yes⟩ := HardImage.Controls.opposite_after_normalization
  exact ⟨fun sat => no ((HardImage.image_exact _).mpr ((image_exact _).mp sat)),
    (image_exact _).mpr ((HardImage.image_exact _).mp yes),attempt_misses_image _,attempt_misses_image _⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.RelativeEntry
