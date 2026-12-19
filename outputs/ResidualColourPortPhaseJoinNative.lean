import ResidualColourPortPhaseJoin
import ResidualColourPortPhaseForceNative
import ResidualBinaryTorsoTwoCutEarlyNative

namespace CanonicalResidual.ColourApexFold.PortPhaseJoin

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.BinaryTorsoPath.TwoCut.Early (both_poly)
open PortPhaseForce (Cut)
open TwoPortProjection (interior)
open TwoPortProjection.Discovery (frame)
open TilePartialScan (parts)

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := TileKeys.encPorts
private abbrev H := TileKeys.encNetwork
private abbrev C := encPair H E
private abbrev D := encOption B
private abbrev T := encPair D D
private abbrev F := encPair C (encList V)
private abbrev W := encPair C T
private abbrev A := encPair W V

set_option maxHeartbeats 1200000

theorem guard_poly (same : Bool) : ComputableInPolyTime (fun q : Cut => guard q same) C B := by
  let q := id' (encIn := C)
  let g := q.fst'
  let pins := q.snd'
  let first := bool_not.comp (adjacent_poly.comp (g.prod (pins.fst'.prod pins.fst')))
  let last := bool_not.comp (adjacent_poly.comp (g.prod (pins.snd'.prod pins.snd')))
  let across := bool_or' (const (encOut := B) (!same)) (bool_not.comp adjacent_poly)
  exact bool_and' (bool_and' first last) across

theorem start_poly : ComputableInPolyTime start C T :=
  ((optionSome B).comp (guard_poly true)).prod ((optionSome B).comp (guard_poly false))

theorem local_solve_poly : ComputableInPolyTime localSolve H D := by
  exact (optionElimWithInput (body := fun (_ : Graph) value => some value)
    ColourDomain.HallPeel.solve_graph_poly EdgeCutFactor.solve_graph_poly
    ((optionSome B).comp (snd H B))).of_enc_eq (fun g => by cases h : ColourDomain.HallPeel.solveGraph g <;>
      simp [localSolve,h])

theorem answer_poly (same : Bool) : ComputableInPolyTime (fun q : Cut => answer q same) C D :=
  local_solve_poly.comp (PortPhaseForce.materialize_poly.comp
    ((id' (encIn := C)).prod (const (encOut := B) same)))

private theorem on_interior_poly : ComputableInPolyTime (fun w : Cut × Table => onInterior w.1 w.2) W T := by
  let base := fst C T
  let state := snd C T
  let no := const (encIn := W) (encOut := D) (some false)
  let lo := state.fst'
  let hi := state.snd'
  let same := (beq lo no).ite no (both_poly.comp (lo.prod ((answer_poly true).comp base)))
  let diff := (beq hi no).ite no (both_poly.comp (hi.prod ((answer_poly false).comp base)))
  exact same.prod diff

attribute [local irreducible] onInterior in
theorem advance_poly : ComputableInPolyTime (fun q : (Cut × Table) × List Nat =>
    advance q.1.1 q.1.2 q.2) A T := by
  let before := fst W V
  let q := before.fst'
  let s := before.snd'
  let e := q.snd'
  let nodes := cons' e.fst' (cons' e.snd' (snd W V))
  let build := (induce_poly.comp (q.fst'.prod nodes)).prod e
  let no := const (encIn := A) (encOut := D) (some false)
  let done := bool_and' (beq s.fst' no) (beq s.snd' no)
  exact done.ite s (on_interior_poly.comp (build.prod s))

private theorem table_bits (s : Table) : (T s).length ≤ 16 := by
  obtain ⟨a,b⟩ := s
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

theorem collect_poly : ComputableInPolyTime collect F T := by
  let input := fst C (encList V)
  exact foldlWith (step := advance) input (snd C (encList V)) (start_poly.comp input)
    advance_poly (.const 16) (fun _ _ _ => table_bits _)

attribute [local irreducible] collect parts TwoPortProjection.Discovery.frame in
theorem inspect_poly : ComputableInPolyTime inspect C T :=
  collect_poly.comp ((id' (encIn := C)).prod (TilePartialScan.parts_poly.comp TileScan.frame_polytime))

theorem finish_poly : ComputableInPolyTime finish T D := by
  let a := fst D D
  let b := snd D D
  let yes := const (encIn := T) (encOut := D) (some true)
  let no := const (encIn := T) (encOut := D) (some false)
  exact (bool_or' (beq a yes) (beq b yes)).ite yes
    ((bool_and' (beq a no) (beq b no)).ite no (const (encOut := D) none))

theorem at_pair_poly : ComputableInPolyTime atPair C D := finish_poly.comp inspect_poly

attribute [local irreducible] atPair in
theorem scan_poly : ComputableInPolyTime scan H D :=
  findSome_poly (offer := fun g e => atPair (g,e)) PairQuotient.candidates_poly at_pair_poly

def solveGraph (g : Graph) : Verdict := scan (PortPhaseForce.run g)

theorem solve_graph_exact {g : Graph} {b : Bool} (hit : solveGraph g = some b) :
    b = true ↔ Colourable g 3 := (scan_exact hit).trans (PortPhaseForce.run_exact g)

theorem solve_graph_poly : ComputableInPolyTime solveGraph H D := scan_poly.comp PortPhaseForce.run_poly

def solveCNF (cap : Nat) (f : CNF Nat) : Verdict :=
  let g := PortPhaseForce.run (OrientationFeedback.compile f)
  (scan g).orElse fun _ =>
    (EdgeCutFactor.solveGraph g).orElse fun _ => EdgeCutFactor.solveCNF cap f

theorem solve_cnf_shared (cap : Nat) (f : CNF Nat) :
    solveCNF cap f = (solveGraph (OrientationFeedback.compile f)).orElse
      (fun _ => PortPhaseForce.solveCNF cap f) := rfl


theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF cap f = some b) : b = true ↔ f.Satisfiable := by
  cases test : solveGraph (OrientationFeedback.compile f) with
  | none => exact PortPhaseForce.solve_cnf_exact (by simpa [solve_cnf_shared,test] using hit)
  | some found =>
    have eq : found = b := by simpa [solve_cnf_shared,test] using hit
    subst found
    exact (solve_graph_exact test).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : PortPhaseForce.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases test : solveGraph (OrientationFeedback.compile f) with
  | none => simpa [solve_cnf_shared,test] using previous
  | some found =>
    have proper := (solve_graph_exact test).trans (OrientationFeedback.compile_exact f)
    have agrees : found = b := Bool.eq_iff_iff.mpr (proper.trans (PortPhaseForce.solve_cnf_exact previous).symm)
    simp [solve_cnf_shared,test,agrees]

private theorem prefer_elim (a b : Verdict) : (a.orElse fun _ => b) = a.elim b some := by
  cases a <;> rfl

private theorem prefer_poly {α : Type} {enc : α ↪ List Bool} {primary fallback : α → Verdict}
    (first : ComputableInPolyTime primary enc D) (other : ComputableInPolyTime fallback enc D) :
    ComputableInPolyTime (fun x => (primary x).orElse fun _ => fallback x) enc D :=
  (optionElimWithInput (body := fun (_ : α) value => some value) first other
    ((optionSome B).comp (snd enc B))).of_enc_eq (fun x => congrArg D (prefer_elim (primary x) (fallback x)))

attribute [local irreducible] scan PortPhaseForce.run OrientationFeedback.compile
  EdgeCutFactor.solveGraph EdgeCutFactor.solveCNF in
theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF D := by
  let graph := fst H encCNF
  let source := snd H encCNF
  let old := prefer_poly (EdgeCutFactor.solve_graph_poly.comp graph)
    ((EdgeCutFactor.solve_cnf_poly cap).comp source)
  let built := (PortPhaseForce.run_poly.comp OrientationFeedback.compile_poly).prod (id' (encIn := encCNF))
  unfold solveCNF
  exact (prefer_poly (scan_poly.comp graph) old).comp built


end CanonicalResidual.ColourApexFold.PortPhaseJoin
