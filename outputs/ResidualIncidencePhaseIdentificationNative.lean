import ResidualIncidencePhaseIdentificationClosure

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs (eligible_pair_poly shared_rows_poly local_rows_poly pairs_poly eligiblePair pairs)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (pivots_poly state_bits_bound state_bound_poly narrow)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 2050000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev K := encPair N N
private abbrev I := encPair F K
private abbrev D := encPair F F
private abbrev Cells := encPair D D
private abbrev SheetEnc := encPair F Cells
private abbrev Checks := encPair F D
private abbrev Fold := encPair I B
private abbrev Out := encOption F
private abbrev Verdict := encOption B

private theorem binary_rows_poly : ComputableInPolyTime binaryRows F F := by
  let row := snd F R
  let size := (length_list L).comp row
  exact filterWithInput (test := fun (_ : Rows) r => decide (r.length ≤ 2))
    id' (unary_le' size (const 2))

private theorem restrict_at_poly (p q : Bool) :
    ComputableInPolyTime (fun z : Rows × (Nat × Nat) => (z.1.restrict z.2.1 p).restrict z.2.2 q) I F := by
  let pair := snd F K
  let atX := TwoTerminal.restrict_poly.comp ((fst F K).prod (pair.fst'.prod (const p)))
  exact TwoTerminal.restrict_poly.comp (atX.prod (pair.snd'.prod (const q)))

private theorem banks_poly :
    ComputableInPolyTime (fun z : Rows × (Nat × Nat) => banks z.1 z.2.1 z.2.2) I Cells :=
  ((restrict_at_poly false false).prod (restrict_at_poly false true)).prod
    ((restrict_at_poly true false).prod (restrict_at_poly true true))

theorem prepare_poly :
    ComputableInPolyTime (fun z : Rows × (Nat × Nat) => prepare z.1 z.2.1 z.2.2) I SheetEnc :=
  (binary_rows_poly.comp shared_rows_poly).prod (banks_poly.comp (local_rows_poly.prod (snd F K)))

private theorem falsify_poly : ComputableInPolyTime falsify R F := by
  let neg := (fst N B).prod (bool_not.comp (snd N B))
  exact map (cons' neg (const (encOut := R) []))

attribute [local irreducible] falsify in
private theorem test_poly :
    ComputableInPolyTime (fun z : (Rows × Clause') × Clause' => test z.1.1 z.1.2 z.2)
      (encPair (encPair F R) R) F := by
  let first := fst (encPair F R) R
  let left := falsify_poly.comp first.snd'
  let right := falsify_poly.comp (snd (encPair F R) R)
  exact listAppend' (listAppend' first.fst' left) right

attribute [local irreducible] test in
theorem covered_poly :
    ComputableInPolyTime (fun z : Rows × (Rows × Rows) => covered z.1 z.2.1 z.2.2) Checks B := by
  let row := encPair Checks R
  let both := fst row R
  let x := both.snd'
  let y := snd row R
  let query := test_poly.comp ((both.fst'.fst'.prod x).prod y)
  let refute := bool_not.comp (TwoSAT.computableInPolyTime_solve.comp query)
  let scan := allWithInput (test := fun (z : (Rows × (Rows × Rows)) × Clause') s =>
    !TwoSAT.solve (test z.1.1 z.2 s)) (fst Checks R).snd'.snd' refute
  exact allWithInput (test := fun (z : Rows × (Rows × Rows)) r =>
    z.2.2.all fun s => !TwoSAT.solve (test z.1 r s)) (snd F D).fst' scan

attribute [local irreducible] covered in
private theorem straight_poly : ComputableInPolyTime (fun d : Sheet => canIdentify d false) SheetEnc B := by
  let exterior := fst F Cells
  let selected := snd F Cells
  let retained := selected.fst'.fst'.prod selected.snd'.snd'
  let first := listAppend' exterior selected.fst'.snd'
  let second := listAppend' exterior selected.snd'.fst'
  exact bool_and' (covered_poly.comp (first.prod retained)) (covered_poly.comp (second.prod retained))

attribute [local irreducible] covered in
private theorem crossed_poly : ComputableInPolyTime (fun d : Sheet => canIdentify d true) SheetEnc B := by
  let exterior := fst F Cells
  let selected := snd F Cells
  let retained := selected.fst'.snd'.prod selected.snd'.fst'
  let first := listAppend' exterior selected.fst'.fst'
  let second := listAppend' exterior selected.snd'.snd'
  exact bool_and' (covered_poly.comp (first.prod retained)) (covered_poly.comp (second.prod retained))

attribute [local irreducible] canIdentify in
private theorem choose_flip_poly : ComputableInPolyTime chooseFlip SheetEnc (encOption B) :=
  straight_poly.ite (const (some false)) (crossed_poly.ite (const (some true)) (const none))

private theorem rename_poly :
    ComputableInPolyTime (fun p : ((Nat × Nat) × Bool) × Literal Nat =>
      SignedPropagationSubstitution.rename (substitution p.1.1.1 p.1.1.2 p.1.2) p.2)
      (encPair (encPair K B) L) L := by
  let key := fst (encPair K B) L
  let lit := snd (encPair K B) L
  let moved := beq lit.fst' key.fst'.snd'
  let sign := key.snd'.ite (bool_not.comp lit.snd') lit.snd'
  let result := moved.ite (key.fst'.fst'.prod sign) lit
  apply result.of_enc_eq
  intro p
  by_cases eq : p.2.1 = p.1.1.2 <;> simp [SignedPropagationSubstitution.rename,substitution,
    SignedPropagationSubstitution.signedValue,eq]

private theorem mapped_row_poly :
    ComputableInPolyTime (fun p : ((Rows × (Nat × Nat)) × Bool) × Clause' =>
      p.2.map (SignedPropagationSubstitution.rename (substitution p.1.1.2.1 p.1.1.2.2 p.1.2)))
      (encPair Fold R) R := by
  let src := fst (encPair Fold R) L
  let key := src.fst'.fst'.snd'.prod src.fst'.snd'
  exact mapWithInput (f := fun (p : ((Rows × (Nat × Nat)) × Bool) × Clause') l =>
    SignedPropagationSubstitution.rename (substitution p.1.1.2.1 p.1.1.2.2 p.1.2) l)
    (snd Fold R) (rename_poly.comp (key.prod (snd (encPair Fold R) L)))

attribute [local irreducible] SignedPropagationSubstitution.rename in
theorem identify_poly :
    ComputableInPolyTime (fun p : (Rows × (Nat × Nat)) × Bool => identify p.1.1 p.1.2.1 p.1.2.2 p.2)
      Fold F := by
  have mapped := mapWithInput (f := fun (p : (Rows × (Nat × Nat)) × Bool) r =>
    r.map (SignedPropagationSubstitution.rename (substitution p.1.2.1 p.1.2.2 p.2)))
    (fst I B).fst' mapped_row_poly
  exact (filter (bool_not.comp HornPair.tautology_poly)).comp mapped

attribute [local irreducible] identify prepare chooseFlip eligiblePair in
private theorem offer_poly :
    ComputableInPolyTime (fun p : Rows × (Nat × Nat) => offer p.1 p.2.1 p.2.2) I Out := by
  let fold := optionMapWithInput (f := fun (p : Rows × (Nat × Nat)) b => identify p.1 p.2.1 p.2.2 b)
    (choose_flip_poly.comp prepare_poly) identify_poly
  exact eligible_pair_poly.ite fold (const none)

attribute [local irreducible] offer pairs in
private theorem next_poly : ComputableInPolyTime next F Out := findSome_poly pairs_poly offer_poly

attribute [local irreducible] next in
private theorem step_poly : ComputableInPolyTime step F F := optionGetDWithInput next_poly id'

private def Bounded (root : Rows) (_ : Nat) (state : Rows) : Prop :=
  state.length ≤ root.length ∧ state.vars ⊆ root.vars ∧ (state = root ∨ narrow state = true)

private theorem bounded_step {root state : Rows} {k : Nat} (before : Bounded root k state) :
    Bounded root (k+1) (step state) := by
  obtain ⟨_,count,names,shape⟩ := step_invariants state
  refine ⟨count.trans before.1,fun _ h => before.2.1 (names h),?_⟩
  rcases shape with same | thin
  · rw [same]; exact before.2.2
  · exact Or.inr thin

theorem close_poly : ComputableInPolyTime close F F :=
  (iterate_spec ((length_list N).comp pivots_poly) id' step_poly Bounded
    (fun _ => ⟨le_rfl,fun _ h => h,Or.inl rfl⟩) (fun _ _ _ _ h => bounded_step h)
    state_bound_poly (fun _ _ _ _ h => state_bits_bound h.1 h.2.1 h.2.2)).1

private theorem finish_poly : ComputableInPolyTime finish F Verdict := by
  let prior := WidthDescent.solve_poly
  let leaf := CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.leaf_poly
  let selected := optionElimWithInput (body := fun (_ : Rows) b => some b)
    prior leaf ((optionSome B).comp (snd F B))
  exact selected.of_enc_eq (fun f => by unfold finish; cases WidthDescent.solve f <;> rfl)

attribute [local irreducible] close finish in
theorem solve_poly : ComputableInPolyTime solve F Verdict := by
  let tail := CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.narrow_poly.ite (finish_poly.comp close_poly) (const none)
  let chosen := optionElimWithInput (body := fun (_ : Rows) b => some b)
    WidthDescent.solve_poly tail ((optionSome B).comp (snd F B))
  exact chosen.of_enc_eq (fun f => by unfold solve; cases WidthDescent.solve f <;> rfl)

#print axioms covered_poly
#print axioms prepare_poly
#print axioms identify_poly
#print axioms close_poly
#print axioms solve_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification
