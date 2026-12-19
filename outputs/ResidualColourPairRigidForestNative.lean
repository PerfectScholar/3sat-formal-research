import ResidualColourPairRigidForestDecision
import ResidualColourPairRigidSeparatorNative
import ResidualColourPaletteFlagsNative

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Erase (Pattern inspect)
open TwoPortProjection.Discovery (component_poly)
open CanonicalResidual.ParityElimination.WidthTwo
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev B := encBool
private abbrev N := encName
private abbrev V := encNames
private abbrev Vs := encList V
private abbrev E := encEdge
private abbrev Es := encEdges
private abbrev H := encNetwork
private abbrev T := encPair H (encPair V V)
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev P := encPair T O
private abbrev A := encPair H N
private abbrev W := encPair P Es
private abbrev R := encPair W N
private abbrev D := encOption B

set_option maxHeartbeats 1100000

theorem mobile_poly : ComputableInPolyTime mobile P V :=
  outside_poly.comp (id'.prod rigid_poly)

theorem mobile_graph_poly : ComputableInPolyTime mobileGraph P H :=
  outside_graph_poly.comp (id'.prod rigid_poly)

theorem key_poly : ComputableInPolyTime (fun q : Graph × Nat => key q.1 q.2) A N := by
  let g := fst H N
  let ofRoot := SignedPairs.PaletteQuotient.root_poly.comp (g.fst'.prod (g.snd'.prod (snd H N)))
  exact ofRoot.of_enc_eq (fun _ => rfl)

theorem keys_poly : ComputableInPolyTime keys H V :=
  (AutarkyProfile.dedup_poly N).comp (mapWithInput (f := key) (fst V Es) key_poly)

private theorem directed_poly : ComputableInPolyTime directed E Es :=
  cons' id' (cons' ((snd N N).prod (fst N N)) (const []))

private theorem joins_poly :
    ComputableInPolyTime (fun q : Prepared × Edge => joins q.1 q.2) (encPair P E) B := by
  let s := fst P E
  let e := snd P E
  exact bool_and' (contains (mobile_poly.comp s) e.fst') (contains (rigid_poly.comp s) e.snd')

private theorem join_keys_poly :
    ComputableInPolyTime (fun q : Prepared × Edge => joinKeys q.1 q.2) (encPair P E) E := by
  let s := fst P E
  let e := snd P E
  let left := key_poly.comp ((mobile_graph_poly.comp s).prod e.fst')
  let right := key_poly.comp ((rigid_graph_poly.comp s).prod e.snd')
  exact left.prod right

theorem seams_poly : ComputableInPolyTime seams P Es := by
  let arcs := (flatten E).comp ((map directed_poly).comp ((snd V Es).comp (joint_poly.comp (fst T O))))
  let kept := filterWithInput (test := joins) arcs joins_poly
  exact (AutarkyProfile.dedup_poly E).comp (mapWithInput (f := joinKeys) kept join_keys_poly)

private theorem incident_poly :
    ComputableInPolyTime (fun q : List Edge × Nat => incident q.1 q.2) (encPair Es N) V := by
  let scope := encPair Es N
  let arc := snd scope E
  let hits := beq arc.fst' (fst scope E).snd'
  let all := filterWithInput (test := fun (q : List Edge × Nat) e => e.1 == q.2) (fst Es N) hits
  exact (map (snd N N)).comp all

theorem patch_with_poly :
    ComputableInPolyTime (fun q : (Prepared × List Edge) × Nat => patchWith q.1.1 q.1.2 q.2) R V := by
  let context := fst W N
  let s := context.fst'
  let x := snd W N
  let mobilePart := component_poly.comp ((mobile_graph_poly.comp s).prod x)
  let touching := incident_poly.comp (context.snd'.prod x)
  let rigidPart := component_poly.comp
    ((rigid_graph_poly.comp (s.comp (fst R N))).prod (snd R N))
  let localNames := flatMapWithInput
    (f := fun (q : (Prepared × List Edge) × Nat) v => zone (rigidGraph q.1.1) v) touching rigidPart
  exact listAppend' mobilePart localNames

theorem board_with_poly :
    ComputableInPolyTime (fun e : Prepared × List Edge => boardWith e.1 e.2) W Vs := by
  let s := fst P Es
  let hard := rigid_graph_poly.comp s
  let hardKeys := keys_poly.comp hard
  let softKeys := keys_poly.comp (mobile_graph_poly.comp s)
  let hardParts := mapWithInput (f := fun (q : Prepared × List Edge) v => zone (rigidGraph q.1) v)
    hardKeys (component_poly.comp ((hard.comp (fst W N)).prod (snd W N)))
  let softParts := mapWithInput (f := fun (q : Prepared × List Edge) v => patchWith q.1 q.2 v)
    softKeys patch_with_poly
  exact listAppend' hardParts softParts

theorem solve_with_poly :
    ComputableInPolyTime (fun q : Prepared × List Edge => solveWith q.1 q.2) W D := by
  let s := fst P Es
  let gate := SupportForest.forestCheck_poly.comp (snd P Es)
  let args := s.prod board_with_poly
  let run := solve_board_poly.comp args
  exact (s.snd'.fst'.ite (const (encOut := D) (some false)) (gate.ite run (const (encOut := D) none))).of_enc_eq
    (fun _ => rfl)

theorem solve_prepared_poly : ComputableInPolyTime solvePrepared P D := by
  let args := (id' (encIn := P)).prod seams_poly
  exact (solve_with_poly.comp args).of_enc_eq (fun _ => rfl)

theorem attempt_poly : ComputableInPolyTime attempt A D :=
  (shape_poly.ite (solve_prepared_poly.comp prepare_poly) (const (encOut := D) none)).comp Erase.inspect_poly

theorem answer_graph_poly : ComputableInPolyTime answerGraph H D :=
  findSome_poly (offer := fun g v => attempt (g,v)) (fst V Es) attempt_poly

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => Rigid.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact Rigid.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : Rigid.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (Rigid.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (Rigid.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest
