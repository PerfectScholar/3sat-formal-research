import ResidualColourPairRigidSelectorSharedScaffold

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (encSystem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (encOracle)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev B := encBool
private abbrev N := encNat
private abbrev V := encNames
private abbrev X := encSystem
private abbrev Js := encChoices
private abbrev S := encState
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev D := encOption B
private abbrev H := encNetwork
private abbrev P := encPair (encPair H (encPair V V)) encOracle
private abbrev K := encPair P V
private abbrev A := encPair H N
private abbrev M := encPair X C
private abbrev T := encPair C M
private abbrev I := encPair B C

set_option maxHeartbeats 1500000

theorem learned_rows_poly : ComputableInPolyTime learnedRows M C := by
  let report := (Local.build_poly 1 4).comp ((id' (encIn := M)).prod Reports.layout_poly)
  exact (Reports.assemble_poly.comp ((const (encOut := C) []).prod report)).of_enc_eq (fun _ => rfl)

theorem readouts_poly :
    ComputableInPolyTime (fun p : Mixed × CNF Nat => readouts p.1 p.2) (encPair M C) C :=
  learned_rows_poly.comp (Feedback.Ground.ground_poly.comp Saturation.augment_poly)

theorem round_poly : ComputableInPolyTime (fun p : Plan × CNF Nat => round p.1 p.2) (encPair T C) C := by
  let W := encPair T C
  let items := readouts_poly.comp ((fst T C).snd'.prod (snd T C))
  let V := encPair W C
  let data := fst V R
  let row := snd V R
  let test := bool_or' (contains data.fst'.snd' row) (contains data.snd' row)
  have keep := filterWithInput (test := fun (p : (Plan × CNF Nat) × CNF Nat) r =>
    p.1.2.contains r || p.2.contains r) (fst W C).fst'.fst' test
  exact (keep.comp (id'.prod items)).of_enc_eq (fun _ => rfl)

theorem tick_poly : ComputableInPolyTime (fun p : Plan × Loop => tick p.1 p.2) (encPair T I) I := by
  let W := encPair T I
  let state := snd T I
  let next := round_poly.comp ((fst T I).prod state.snd')
  let V := encPair W C
  let advance := (bool_not.comp (beq (snd W C) (fst W C).snd'.snd')).prod (snd W C)
  exact (state.fst'.ite (advance.comp ((id' (encIn := W)).prod next)) state).of_enc_eq (fun _ => rfl)

theorem close_poly : ComputableInPolyTime close T C := by
  let pool := fst C M
  let fuel := (length_list R).comp pool
  let size := (PolyBounded.const 3).add pool.polyBounded_length
  let good (p : Plan) (_ : Nat) (st : Loop) := st.2.Sublist p.1
  have init : ∀ p : Plan, good p 0 (true,[]) := fun _ => List.nil_sublist _
  have onward (p : Plan) (i : Nat) (st : Loop) (_ : i < p.1.length)
      (earlier : good p i st) : good p (i+1) (tick p st) := by
    cases flag : st.1
    · simpa [good,tick,flag] using earlier
    · have sub : (round p st.2).Sublist p.1 := List.filter_sublist
      simpa [good,tick,flag] using sub
  have iter := (iterateWith_spec (step := tick) (id' (encIn := T)) fuel
    (const (encOut := I) (true,[])) tick_poly good init onward size ?_).1
  · exact (snd B C).comp iter
  · intro p _ st _ sub
    have h := length_encList_sublist R sub
    change (C st.2).length ≤ (C p.1).length at h
    change (encPair encBool C st).length ≤ 3 + (C p.1).length
    simp only [length_encPair,encBool_apply,List.length_singleton]
    omega

theorem reduced_poly : ComputableInPolyTime reduced M M :=
  Feedback.Ground.ground_poly.comp
    (Saturation.augment_poly.comp ((id' (encIn := M)).prod (close_poly.comp Saturation.plan_poly)))

theorem mixed_poly : ComputableInPolyTime mixed M D := by
  let width := (computableInPolyTime_all_length_le 2).comp (snd X C)
  exact (width.ite ((Local.attempt_poly 1 4).comp reduced_poly) (const (encOut := D) none)).of_enc_eq (fun _ => rfl)

theorem once_poly : ComputableInPolyTime once M D := by
  let width := (computableInPolyTime_all_length_le 2).comp (snd X C)
  let augmented := (fst X C).prod (listAppend' (snd X C) learned_rows_poly)
  let attempt := (Local.attempt_poly 1 4).comp (Feedback.Ground.ground_poly.comp augmented)
  exact (width.ite attempt (const (encOut := D) none)).of_enc_eq (fun _ => rfl)

theorem after_localization_poly : ComputableInPolyTime afterLocalization M D :=
  BinaryTorsoPath.Mixed.orElse_poly once_poly
    (BinaryTorsoPath.Mixed.orElse_poly mixed_poly (Local.attempt_poly 1 4))

theorem solve_state_poly : ComputableInPolyTime solveState S D :=
  BinaryTorsoPath.Mixed.orElse_poly Selectors.primary_poly
    (BinaryTorsoPath.Mixed.orElse_poly (after_localization_poly.comp Ownership.localize_poly)
      RowValues.solve_state_poly)

theorem solve_board_poly : ComputableInPolyTime solveBoard Js D :=
  solve_state_poly.comp Contextual.close_poly

theorem solve_prepared_poly : ComputableInPolyTime solvePrepared P D := by
  let setup := (id' (encIn := P)).prod rigid_poly
  let answer := optionElimWithInput (body := fun (_ : Context) qs => solveBoard qs)
    Contextual.program_poly (const (encOut := D) none) (solve_board_poly.comp (snd K Js))
  let run := (fst P V).snd'.fst'.ite (const (encOut := D) (some false)) answer
  exact (run.comp setup).of_enc_eq (fun s => by
    simp only [solvePrepared,solveWith,Function.comp_apply]
    cases Contextual.program (s,rigid s) <;> rfl)

theorem attempt_poly : ComputableInPolyTime attempt A D :=
  (shape_poly.ite (solve_prepared_poly.comp prepare_poly) (const (encOut := D) none)).comp Erase.inspect_poly

theorem answer_graph_poly : ComputableInPolyTime answerGraph H D :=
  findSome_poly (offer := fun g v => attempt (g,v)) (fst V encEdges) attempt_poly

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (Feedback.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold
