import ResidualSharedXORPropagation
import ResidualSharedXORFactorsNative
import ResidualAffineDisjointCoverNative

namespace CanonicalResidual.PhaseJoin.SharedXORFactors.Propagation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineDenialFusion (Query encQuery)
open AffineClauseLearning (pin)
open PrivateXORProjection (Loads encLoads)

private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit
private abbrev encContext := encPair encState encSystem
private abbrev encRound := encPair encContext encSystem
private abbrev encBoardFactor := encPair encSystem encLoads
private abbrev encEntailment := encPair encBoardFactor encEqn

private theorem pins_poly : ComputableInPolyTime pins encRow encSystem := map AffineClauseLearning.pin_poly

theorem consequence_poly : ComputableInPolyTime consequence encEntailment encBool := by
  let p := fst encEntailment encRow
  let t := snd encEntailment encRow
  let board := listAppend' (pins_poly.comp t) p.fst'.fst'
  let machine := AffineWidthTwo.implies_poly.comp (board.prod p.snd')
  exact allWithInput (test := fun (p : (Equations × Loads) × Eqn) t =>
    AffineWidthTwo.implies (pins t ++ p.1.1,p.2)) (terms_poly.comp (fst encBoardFactor encEqn).snd') machine

private theorem pool_poly : ComputableInPolyTime pool encState encSystem := by
  have packed := flatMapWithInput (f := fun (_ : List Loads) f => terms f) (id' (encIn := encFactors))
    (terms_poly.comp (snd encFactors encLoads))
  have terms := (flatten encLit).comp (packed.comp (snd encQuery encFactors))
  exact cons' (const (⟨[],true⟩ : Eqn)) ((map AffineClauseLearning.pin_poly).comp terms)

private theorem active_poly : ComputableInPolyTime (fun p : Context × Equations => active p.1 p.2) encRound encSystem := by
  let x := fst encContext encSystem
  let p := fst encRound encEqn
  have kept := filterWithInput (test := fun (p : Context × Equations) e => !p.2.contains e) x.snd'
    (bool_not.comp (contains p.snd' (snd encRound encEqn)))
  exact listAppend' x.fst'.fst'.fst' kept

private theorem advance_poly : ComputableInPolyTime (fun p : Context × Equations => advance p.1 p.2) encRound encSystem := by
  let outer := encPair encRound encEqn
  let p := fst outer encLoads
  let f := snd outer encLoads
  let board := active_poly.comp p.fst'
  have check := consequence_poly.comp ((board.prod f).prod p.snd')
  have each := anyWithInput (test := fun (p : (Context × Equations) × Eqn) f => consequence ((active p.1.1 p.1.2,f),p.2))
    (fst encRound encEqn).fst'.fst'.snd' check
  exact filterWithInput (test := fun (p : Context × Equations) e =>
    !p.1.1.2.any (fun f => consequence ((active p.1 p.2,f),e))) (snd encContext encSystem) (bool_not.comp each)

private theorem learn_poly : ComputableInPolyTime learn encContext encSystem := by
  let input := snd encState encSystem
  refine iterateWith (par := id) (step := advance) id' ((length_list encEqn).comp input)
    input advance_poly input.polyBounded_length ?_
  intro p i _
  exact length_encList_sublist encEqn (iterate_sublist p i p.2)

theorem strengthen_poly : ComputableInPolyTime strengthen encState encState := by
  let ctx := (id' (encIn := encState)).prod pool_poly
  let board := active_poly.comp (ctx.prod (learn_poly.comp ctx))
  let q := fst encQuery encFactors
  exact (board.prod q.snd').prod (snd encQuery encFactors)

private theorem guaranteed_poly : ComputableInPolyTime guaranteed encBoardFactor encBool := by
  let e := encPair encBoardFactor encRow
  let p := fst e encLit
  let l := snd e encLit
  have probe := AffineWidthTwo.implies_poly.comp (p.fst'.fst'.prod (AffineClauseLearning.pin_poly.comp l))
  have all := allWithInput (test := fun (p : (Equations × Loads) × Clause Nat) l =>
    AffineWidthTwo.implies (p.1.1,pin l)) (snd encBoardFactor encRow) probe
  exact anyWithInput (test := fun (p : Equations × Loads) (t : Clause Nat) =>
    t.all (fun l => AffineWidthTwo.implies (p.1,pin l))) (terms_poly.comp (snd encSystem encLoads)) all

private theorem decideStrengthened_poly : ComputableInPolyTime decideStrengthened encState (encOption encBool) := by
  let q := fst encQuery encFactors
  let p := fst encState encLoads
  let f := snd encState encLoads
  have live := XORSAT.computableInPolyTime_solve.comp q.fst'
  have every := allWithInput (test := fun (s : State) f => guaranteed (s.1.1,f))
    (snd encQuery encFactors) (guaranteed_poly.comp (p.fst'.fst'.prod f))
  exact live.ite (every.ite (AffineClauseVolume.solve_poly.comp q) (const none)) (const (some false))

theorem solve_poly : ComputableInPolyTime solve encState (encOption encBool) := decideStrengthened_poly.comp strengthen_poly

def solveQuery (q : Query) : Option Bool := solve (SharedXORFactors.normalize q)

theorem solveQuery_exact {q : Query} {b : Bool} (found : solveQuery q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q := (solve_exact found).trans (normalize_sat q)

theorem solveQuery_poly : ComputableInPolyTime solveQuery encQuery (encOption encBool) :=
  solve_poly.comp SharedXORFactors.normalize_poly

end CanonicalResidual.PhaseJoin.SharedXORFactors.Propagation

#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Propagation.solveQuery_exact
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Propagation.solveQuery_poly
