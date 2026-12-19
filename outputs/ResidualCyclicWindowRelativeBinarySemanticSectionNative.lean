import ResidualCyclicWindowRelativeBinarySemanticSection

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SemanticSection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open SeparatorRank (candidates candidates_poly)
open AffineTriangularPivots (pivots_poly)
open BinaryTorsoPath.Mixed (orElse_poly orElse_sound)

private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev E := PhaseJoin.AffineRows.encEqn
private abbrev U := encPair S Ns
private abbrev W := encPair S G

attribute [local irreducible] ComputableInPolyTime
set_option maxRecDepth 13000
set_option maxHeartbeats 1500000

theorem pins_poly : ComputableInPolyTime pins Ns R :=
  map (id'.prod (const (encOut := B) false))

attribute [local irreducible] Grounding.reduceRow pins CNF.restrictList in
theorem ground_poly :
    ComputableInPolyTime (fun p : State × List Nat => ground p.1 p.2) U S := by
  let s := fst S Ns
  let p := pins_poly.comp (snd S Ns)
  let names := fst U E
  let row := snd U E
  let changed := Grounding.reduce_row_poly.comp ((p.comp names).prod row)
  let equations := mapWithInput (f := fun (p : State × List Nat) e => Grounding.reduceRow (pins p.2) e)
    s.fst' changed
  let body := CanonicalResidual.SemanticSupport.FloodClosure.restrictList_poly.comp (s.snd'.prod p)
  exact equations.prod body

attribute [local irreducible] ground candidates Periods.directions Periods.Repair.relax in
theorem normalize_poly : ComputableInPolyTime normalize S S := by
  let s := fst S G
  let d := snd S G
  let selected := pivots_poly.comp (d.prod (candidates_poly.comp s))
  let repaired := Periods.Repair.relax_poly.comp (s.fst'.prod d)
  let process := ground_poly.comp ((repaired.prod s.snd').prod selected)
  exact process.comp (id'.prod (Periods.directions_poly.comp (snd G F)))


def solveSection (cap : Nat) (s : State) : Option Bool :=
  (ComponentRank.solveMixed cap s).orElse (fun _ => SeparatorRank.TripleRepeat.fallback cap s)

theorem solveSection_exact {cap : Nat} {s : State} {b : Bool} (out : solveSection cap s = some b) :
    b = true ↔ Satisfiable s :=
  orElse_sound (fun _ => ComponentRank.solveMixed_exact) (fun _ => SeparatorRank.TripleRepeat.fallback_exact) out

attribute [local irreducible] ComponentRank.solveMixed SeparatorRank.TripleRepeat.fallback in
theorem solveSection_poly (cap : Nat) : ComputableInPolyTime (solveSection cap) S O :=
  orElse_poly (ComponentRank.solveMixed_poly cap) (SeparatorRank.TripleRepeat.fallback_poly cap)

def quotientAttempt (cap : Nat) (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then
    solveSection cap (normalize (Periods.framed s))
  else none

theorem quotientAttempt_exact {cap : Nat} {s : State} {b : Bool}
    (out : quotientAttempt cap s = some b) : b = true ↔ Satisfiable s := by
  unfold quotientAttempt at out
  split at out
  · rename_i checked
    have narrow : Small s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp checked r hr)
    have framed := Periods.framed_exact narrow
    exact ((solveSection_exact out).trans (normalize_sat framed.1)).trans framed.2
  · contradiction

attribute [local irreducible] solveSection normalize Periods.framed in
theorem quotientAttempt_poly (cap : Nat) : ComputableInPolyTime (quotientAttempt cap) S O :=
  ((computableInPolyTime_all_length_le 2).comp (snd G F)).ite
    ((solveSection_poly cap).comp (normalize_poly.comp Periods.framed_poly)) (const none)

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (quotientAttempt cap s).orElse (fun _ => SeparatorRank.TripleRepeat.solveMixed cap s)

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (out : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  orElse_sound (fun _ => quotientAttempt_exact) (fun _ => SeparatorRank.TripleRepeat.solveMixed_exact) out

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool}
    (old : SeparatorRank.TripleRepeat.solveMixed cap s = some b) : solveMixed cap s = some b := by
  unfold solveMixed
  cases h : quotientAttempt cap s with
  | none => exact old
  | some a =>
    have same := Bool.eq_iff_iff.mpr ((quotientAttempt_exact h).trans (SeparatorRank.TripleRepeat.solveMixed_exact old).symm)
    exact congrArg some same

attribute [local irreducible] quotientAttempt SeparatorRank.TripleRepeat.solveMixed in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  orElse_poly (quotientAttempt_poly cap) (SeparatorRank.TripleRepeat.solveMixed_poly cap)

#print axioms normalize_poly
#print axioms quotientAttempt_exact
#print axioms solveMixed_exact
#print axioms solveMixed_retains
#print axioms solveMixed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SemanticSection
