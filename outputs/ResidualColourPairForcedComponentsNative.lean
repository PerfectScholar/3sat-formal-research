import ResidualColourPairForcedComponentDecision
import ResidualColourPairPhaseComponentsNative

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Erase (Pattern inspect)
open TwoPortProjection.Discovery (component_poly)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle encOracle)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev B := encBool
private abbrev N := encName
private abbrev V := encNames
private abbrev Vs := encList V
private abbrev Es := encEdges
private abbrev H := encNetwork
private abbrev T := encPair H (encPair V V)
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev A := encPair H N
private abbrev P := encPair T O
private abbrev Q := encPair P V
private abbrev I := encPair Q N
private abbrev D := encOption B

set_option maxHeartbeats 950000

theorem prepare_poly : ComputableInPolyTime prepare T P :=
  id'.prod (GuardImplicationTable.build_poly.comp frame_poly)

theorem remaining_poly : ComputableInPolyTime remaining P V := by
  let source := (fst V Es).comp (Erase.erase_poly.comp (fst T O))
  let read := (forced_poly true).comp ((fst P N).snd'.prod (snd P N))
  exact filterWithInput (test := fun (s : Prepared) v => !forced s.2 v true) source (bool_not.comp read)

theorem reduced_poly : ComputableInPolyTime reduced P H :=
  induce_poly.comp ((joint_poly.comp (fst T O)).prod remaining_poly)

theorem pieces_poly : ComputableInPolyTime pieces P Vs := by
  let read := component_poly.comp ((reduced_poly.comp (fst P N)).prod (snd P N))
  exact (AutarkyProfile.dedup_poly V).comp (mapWithInput (f := piece) remaining_poly read)

theorem possible_poly (b : Bool) :
    ComputableInPolyTime (fun v : Oracle × Nat => possible v.1 v.2 b) (encPair O N) B := by
  let name := snd O N
  let left := name.prod (const (encOut := B) b)
  let right := name.prod (const (encOut := B) (!b))
  exact bool_not.comp (GuardImplicationTable.precedes_poly.comp ((fst O N).prod (left.prod right)))

theorem test_poly (b : Bool) :
    ComputableInPolyTime (fun q : Scope × Nat => test q.1 q.2 b) I B := by
  let q := fst Q N
  let root := snd Q N
  let args := q.fst'.snd'.prod root
  let admitted := (possible_poly b).comp args
  let candidateAt := (candidate_poly b).comp ((args.comp (fst I N)).prod (snd I N))
  let scope := filterWithInput (test := fun (data : Scope × Nat) v =>
    !(candidate data.1.1.2 data.2 b v)) q.snd' (bool_not.comp candidateAt)
  let parity := LearnedSign.SharedParity.parity_cnf_poly.comp (q.fst'.fst'.prod scope)
  exact (bool_and' admitted (TwoSAT.computableInPolyTime_solve.comp parity)).of_enc_eq (fun _ => rfl)

theorem solve_part_poly : ComputableInPolyTime solvePart Q D := by
  let r := (fst P V).fst'.prod (snd P V)
  let loc := pick_poly.comp (r.prod (fst P V).snd')
  exact optionMapWithInput (f := testBoth) loc (bool_or' (test_poly false) (test_poly true))

theorem solve_board_poly :
    ComputableInPolyTime (fun q : Prepared × List (List Nat) => solveBoard q.1 q.2) (encPair P Vs) D := by
  let read := solve_part_poly.comp ((fst (encPair P Vs) V).fst'.prod (snd (encPair P Vs) V))
  let answers := mapWithInput (f := fun (s : Prepared × List (List Nat)) ns => solvePart (s.1,ns))
    (snd P Vs) read
  exact PhaseComponents.report_poly.comp answers

theorem solve_prepared_poly : ComputableInPolyTime solvePrepared P D := by
  let answers := mapWithInput (f := fun s ns => solvePart (s,ns)) pieces_poly solve_part_poly
  exact (snd T O).fst'.ite (const (encOut := D) (some false)) (PhaseComponents.report_poly.comp answers)

theorem attempt_poly : ComputableInPolyTime attempt A D :=
  (shape_poly.ite (solve_prepared_poly.comp prepare_poly) (const (encOut := D) none)).comp Erase.inspect_poly

theorem answer_graph_poly : ComputableInPolyTime answerGraph H D :=
  findSome_poly (offer := fun g v => attempt (g,v)) (fst V Es) attempt_poly

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => PhaseComponents.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact PhaseComponents.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : PhaseComponents.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (PhaseComponents.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (PhaseComponents.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced
