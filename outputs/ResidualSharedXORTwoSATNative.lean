import ResidualSharedXORTwoSAT
import ResidualSharedXORPropagationNative
import ResidualPhaseAffineProjectionNative
import ResidualAffineHornRecovered
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime

namespace CanonicalResidual.PhaseJoin.SharedXORFactors.Binary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem encNames)
open PrivateXORProjection (Loads encLoads)
open AffineDenialFusion (Query encQuery)

private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit
private abbrev encTerms := encCNF
private abbrev encBlocks := encList encTerms
private abbrev encPrepared := encPair encQuery encBlocks
private abbrev encAt := encPair encTerms encUnary

private theorem viable_poly : ComputableInPolyTime viable (encPair encSystem encRow) encBool := by
  let p := fst encSystem encRow
  let t := snd encSystem encRow
  exact XORSAT.computableInPolyTime_solve.comp (listAppend' ((map AffineClauseLearning.pin_poly).comp t) p)

theorem live_poly : ComputableInPolyTime live (encPair encSystem encLoads) encTerms := by
  let arg := encPair encSystem encLoads
  have read := (fst arg encRow).fst'.prod (snd arg encRow)
  have keep := filterWithInput (test := fun (p : Equations × Loads) t => viable (p.1,t))
    (terms_poly.comp (snd encSystem encLoads)) (viable_poly.comp read)
  exact (AutarkyProfile.dedup_poly encRow).comp keep

private theorem prepare_poly : ComputableInPolyTime prepare encState encPrepared := by
  let x := fst encState encLoads
  let f := snd encState encLoads
  have each := live_poly.comp (x.fst'.fst'.prod f)
  let q := fst encQuery encFactors
  let s := fst encState encRow
  have kept := AffineCollectiveFusion.active_poly.comp (s.fst'.fst'.prod (snd encState encRow))
  have clean := mapWithInput (f := fun (s : State) (c : Clause Nat) => AffineCollectiveFusion.active (s.1.1,c)) q.snd' kept
  exact (q.fst'.prod clean).prod (mapWithInput (f := fun (s : State) f => live (s.1.1,f)) (snd encQuery encFactors) each)

private theorem reads_poly : ComputableInPolyTime Reads encPrepared encNames := by
  let p := fst encQuery encBlocks
  let bs := snd encQuery encBlocks
  have base := (flatten encLit).comp p.snd'
  have grouped := (flatten encLit).comp ((flatten encRow).comp bs)
  exact (map (fst encNat encBool)).comp (listAppend' base grouped)

set_option maxHeartbeats 2000000 in
private theorem forget_poly : ComputableInPolyTime forget encPrepared encNames := by
  let F := (fst encQuery encBlocks).fst'
  let p := fst encPrepared encNat
  let v := snd encPrepared encNat
  exact filterWithInput (test := fun (p : Prepared) (v : Nat) => !(Reads p).contains v)
    (AffineRows.labels_poly.comp F) (bool_not.comp (PrivateXORProjection.membership_poly.comp ((reads_poly.comp p).prod v)))

attribute [local irreducible] forget AffineRows.project

private theorem boundary_poly : ComputableInPolyTime boundary encPrepared encSystem :=
  AffineRows.project_poly.comp (((fst encQuery encBlocks).fst').prod forget_poly)

private theorem originalVar_poly : ComputableInPolyTime originalVar encNat encNat := binary_mul' (const 2) id'

private theorem lifted_poly : ComputableInPolyTime lifted encLit encLit :=
  (originalVar_poly.comp (fst encNat encBool)).prod (snd encNat encBool)

private theorem units_poly : ComputableInPolyTime units encRow encCNF :=
  map (cons' lifted_poly (const ([] : Clause Nat)))

private theorem guardedRows_poly : ComputableInPolyTime guardedRows (encPair encLit encRow) encCNF := by
  let e := encPair encLit encRow
  let l := (fst e encLit).fst'
  let r := lifted_poly.comp (snd e encLit)
  have pair := cons' l (cons' r (const ([] : Clause Nat)))
  exact mapWithInput (f := fun (p : Literal Nat × Clause Nat) l => [p.1,lifted l]) (snd encLit encRow) pair

private theorem head_poly : ComputableInPolyTime (fun p : Terms × Nat => p.1.headD []) encAt encRow :=
  (headD (encA := encRow) (encL := encList encRow) ([] : Clause Nat)).comp (fst encTerms encUnary)

private theorem paired_poly : ComputableInPolyTime paired encAt encCNF := by
  let ts := fst encTerms encUnary
  let i := unary_to_binary.comp (snd encTerms encUnary)
  let sw := binary_add' (binary_mul' (const 2) i) (const 1)
  have second := listGetDWithInput ts (const 1) ([] : Clause Nat)
  exact listAppend' (guardedRows_poly.comp ((sw.prod (const false)).prod head_poly))
    (guardedRows_poly.comp ((sw.prod (const true)).prod second))

private theorem empty_poly : ComputableInPolyTime (List.isEmpty : Terms → Bool) encTerms encBool := by
  have count := decide_eq' (length_list encRow) (const 0)
  exact count.of_enc_eq (fun p => by cases p <;> rfl)

private theorem emit_poly : ComputableInPolyTime emit encAt encCNF := by
  let ts := fst encTerms encUnary
  have one := decide_eq' ((length_list encRow).comp ts) (const 1)
  exact (empty_poly.comp ts).ite (const ([[]] : CNF Nat)) ((one.ite (units_poly.comp head_poly)) paired_poly)

private theorem blocksCNF_poly : ComputableInPolyTime blocksCNF encBlocks encCNF :=
  flatMapWithInput (f := fun (_ : Blocks) item => emit item) (zipIdx encTerms) (emit_poly.comp (snd encBlocks encAt))

private theorem compiled_poly : ComputableInPolyTime (fun p : Prepared × Equations => compiled p.1 p.2)
    (encPair encPrepared encSystem) encCNF := by
  let p := fst encPrepared encSystem
  let G := snd encPrepared encSystem
  have affine := Cofactor.AffineHorn.asCNF_poly.comp G
  have old := listAppend' p.fst'.snd' affine
  exact listAppend' ((CNF.computableInPolyTime_relabel originalVar_poly).comp old) (blocksCNF_poly.comp p.snd')

private theorem solvePrepared_poly : ComputableInPolyTime solvePrepared encPrepared (encOption encBool) := by
  let plain := (fst encQuery encBlocks).snd'
  let bs := snd encQuery encBlocks
  have noTerm := anyWithInput (test := fun (_ : Prepared) ts => ts.isEmpty) bs
    (empty_poly.comp (snd encPrepared encTerms))
  have narrow := unary_le' ((length_list encLit).comp (snd encPrepared encRow)) (const 2)
  have ordinary := allWithInput (test := fun (_ : Prepared) c => decide (c.length ≤ 2)) plain narrow
  have small := unary_le' ((length_list encRow).comp (snd encPrepared encTerms)) (const 2)
  have choices := allWithInput (test := fun (_ : Prepared) (t : Terms) => decide (t.length ≤ 2)) bs small
  have G := AffineWidthTwo.replace_poly.comp boundary_poly
  have decideHere := optionMapWithInput (f := fun p G => TwoSAT.solve (compiled p G)) G
    (TwoSAT.computableInPolyTime_solve.comp compiled_poly)
  exact noTerm.ite (const (some false)) ((bool_and' ordinary choices).ite decideHere (const none))

theorem solve_poly : ComputableInPolyTime solve encState (encOption encBool) :=
  solvePrepared_poly.comp (prepare_poly.comp Propagation.strengthen_poly)

def solveQuery (q : Query) : Option Bool := solve (SharedXORFactors.normalize q)

theorem solveQuery_exact {q : Query} {b : Bool} (hit : solveQuery q = some b) : b = true ↔ AffineClauseVolume.Satisfiable q :=
  (solve_exact hit).trans (normalize_sat q)

theorem solveQuery_poly : ComputableInPolyTime solveQuery encQuery (encOption encBool) :=
  solve_poly.comp SharedXORFactors.normalize_poly

end CanonicalResidual.PhaseJoin.SharedXORFactors.Binary

#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Binary.solveQuery_exact
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.Binary.solveQuery_poly
