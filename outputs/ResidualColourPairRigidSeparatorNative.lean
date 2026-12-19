import ResidualColourPairRigidSeparatorDecision
import ResidualColourPairForcedComponentsNative

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid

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
private abbrev D := encOption B

set_option maxHeartbeats 950000

theorem rigid_poly : ComputableInPolyTime rigid P V := by
  let check := (forced_poly false).comp ((fst P N).snd'.prod (snd P N))
  exact filterWithInput (test := fun (s : Prepared) v => forced s.2 v false) remaining_poly check

theorem rigid_graph_poly : ComputableInPolyTime rigidGraph P H :=
  induce_poly.comp ((joint_poly.comp (fst T O)).prod rigid_poly)

theorem cuts_poly : ComputableInPolyTime cuts P Vs := by
  let part := component_poly.comp ((rigid_graph_poly.comp (fst P N)).prod (snd P N))
  exact (AutarkyProfile.dedup_poly V).comp (mapWithInput (f := rigidPart) rigid_poly part)

theorem outside_poly : ComputableInPolyTime outside Q V := by
  let trace := (fst Q N).snd'
  let member := contains trace (snd Q N)
  exact filterWithInput (test := fun (q : Cut) v => !q.2.contains v)
    (remaining_poly.comp (fst P V)) (bool_not.comp member)

theorem outside_graph_poly : ComputableInPolyTime outsideGraph Q H :=
  induce_poly.comp ((joint_poly.comp (fst P V).fst').prod outside_poly)

theorem patch_at_poly :
    ComputableInPolyTime (fun q : Cut × Nat => patchAt q.1 q.2) (encPair Q N) V := by
  let part := component_poly.comp ((outside_graph_poly.comp (fst Q N)).prod (snd Q N))
  exact listAppend' (fst Q N).snd' part

theorem scopes_poly : ComputableInPolyTime scopes Q Vs := by
  let patches := mapWithInput (f := patchAt) outside_poly patch_at_poly
  exact cons' (snd P V) ((AutarkyProfile.dedup_poly V).comp patches)

theorem solve_cut_poly : ComputableInPolyTime solveCut Q D := by
  let args := (fst P V).prod scopes_poly
  let run := solve_board_poly.comp args
  exact run.of_enc_eq (fun _ => rfl)

theorem search_poly : ComputableInPolyTime search P D :=
  findSome_poly (offer := fun s cut => solveCut (s,cut)) cuts_poly solve_cut_poly

theorem attempt_poly : ComputableInPolyTime attempt A D :=
  (shape_poly.ite (search_poly.comp prepare_poly) (const (encOut := D) none)).comp Erase.inspect_poly

theorem answer_graph_poly : ComputableInPolyTime answerGraph H D :=
  findSome_poly (offer := fun g v => attempt (g,v)) (fst V Es) attempt_poly

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => Forced.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact Forced.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : Forced.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (Forced.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (Forced.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid
