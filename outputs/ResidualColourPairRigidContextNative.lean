import ResidualColourPairRigidContextDecision
import ResidualColourPairRigidContextClosureNative

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (encOracle)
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
private abbrev P := encPair T O
private abbrev A := encPair H N
private abbrev K := encPair P V
private abbrev Q := encPair K V
private abbrev D := encOption B
private abbrev L := encOption encChoice
private abbrev Ls := encList L
private abbrev Jopt := encOption encChoices

set_option maxHeartbeats 950000

theorem alternatives_poly : ComputableInPolyTime alternatives Q L := by
  let p := (fst K V).fst'
  let args := (p.fst'.prod (snd K V)).prod p.snd'
  let root := PhaseComponents.pick_poly.comp args
  exact optionMapWithInput (f := fun q x => (phase q x false,phase q x true))
    root ((phase_poly false).prod (phase_poly true))

theorem collect_poly : ComputableInPolyTime collect Ls Jopt := by
  let good := allWithInput (test := fun (_ : List (Option Choices)) v => v.isSome) id'
    (optionIsSome (snd Ls L))
  let value := optionGetDWithInput (id' (encIn := L)) (const (encOut := encChoice) ([],[]))
  exact good.ite ((optionSome encChoices).comp (map value)) (const (encOut := Jopt) none)

private theorem board_poly : ComputableInPolyTime board P Vs := by
  let args := (id' (encIn := P)).prod seams_poly
  exact (board_with_poly.comp args).of_enc_eq (fun _ => rfl)

theorem program_poly : ComputableInPolyTime program K Jopt := by
  let xs := mapWithInput (f := fun (c : Context) ns => alternatives (c,ns))
    (board_poly.comp (fst P V)) alternatives_poly
  exact collect_poly.comp xs

theorem solve_prepared_poly : ComputableInPolyTime solvePrepared P D := by
  let setup := (id' (encIn := P)).prod rigid_poly
  let answer := optionElimWithInput (body := fun (_ : Context) qs => solveBoard qs)
    program_poly (const (encOut := D) none) (solve_board_poly.comp (snd K encChoices))
  let run := (fst P V).snd'.fst'.ite (const (encOut := D) (some false)) answer
  exact (run.comp setup).of_enc_eq (fun s => by
    simp only [solvePrepared,solveWith,Function.comp_apply]
    cases program (s,rigid s) <;> rfl)

theorem attempt_poly : ComputableInPolyTime attempt A D :=
  (shape_poly.ite (solve_prepared_poly.comp prepare_poly) (const (encOut := D) none)).comp Erase.inspect_poly

theorem answer_graph_poly : ComputableInPolyTime answerGraph H D :=
  findSome_poly (offer := fun g v => attempt (g,v)) (fst V Es) attempt_poly

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => Affine.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact Affine.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : Affine.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (Affine.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (Affine.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual
