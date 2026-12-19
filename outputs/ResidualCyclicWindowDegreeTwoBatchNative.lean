import ResidualCyclicWindowDegreeTwoBatch
import ResidualTwoTerminalEntry

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeTwoBatch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CommonNeighbors (adjacent adjacent_poly)
open PairProjection.TwoBoundary (point emit_poly)
open BinaryTorsoPath.Mixed (orElse_sound orElse_poly)
open ScheduleAnchors (headFirst headFirst_exact headFirst_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 7500000
set_option maxRecDepth 10000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev T := encPair B (encPair B (encPair B B))
private abbrev I := encPair F Ns
private abbrev G := encPair I Ns
private abbrev O := encOption B

theorem eligible_poly : ComputableInPolyTime eligible F Ns := by
  let degree := (length_list N).comp neighbor_names_poly
  exact filterWithInput (CNF.computableInPolyTime_distinctVars N) (unary_le' degree (const 2))

theorem selected_poly : ComputableInPolyTime selected F Ns := by
  let candidate := encPair I N
  let context := fst candidate N
  let other := snd candidate N
  let pivot := context.snd'
  let seen := adjacent_poly.comp (context.fst'.fst'.prod (pivot.prod other))
  let lower := anyWithInput (test := fun (p : (Formula × List Nat) × Nat) w =>
    decide (w < p.2) && adjacent p.1.1 p.2 w)
    (fst I N).snd' (bool_and' (binary_lt' other pivot) seen)
  let retained := filterWithInput (test := fun (p : Formula × List Nat) v =>
    !(p.2.any fun w => decide (w < v) && adjacent p.1 v w))
    (snd F Ns) (bool_not.comp lower)
  exact retained.comp (id'.prod eligible_poly)

theorem keys_poly : ComputableInPolyTime (fun q : Formula × List Nat => keys q.1 q.2) I (encList Ns) :=
  (AutarkyProfile.dedup_poly Ns).comp (mapWithInput
    (f := fun (q : Formula × List Nat) v => neighborNames q.1 v) (snd F Ns)
    (neighbor_names_poly.comp ((fst I N).fst'.prod (snd I N))))

private theorem ends_poly : ComputableInPolyTime ends Ns E := by
  let head := listHeadDWithInput (id' (encIn := Ns)) (const (encOut := N) 0)
  exact head.prod (listHeadDWithInput (listTail N) head)

private theorem evalPoint_poly (x y : Bool) :
    ComputableInPolyTime (fun q : Formula × (Nat × Nat) => q.1.eval (point q.2 x y))
      (encPair F E) B := by
  let base := encPair F E
  let inner := encPair base R
  let e := (fst inner L).fst'.snd'
  let l := snd inner L
  let value := (beq l.fst' e.fst').ite (const x) (bool_and' (beq l.fst' e.snd') (const y))
  let row := anyWithInput (test := fun (q : (Formula × (Nat × Nat)) × Clause Nat) (l : Literal Nat) =>
    l.eval (point q.1.2 x y)) (snd base R) (beq value l.snd')
  exact allWithInput (test := fun (q : Formula × (Nat × Nat)) (c : Clause Nat) => c.eval (point q.2 x y))
    (fst F E) row

private theorem compatible_poly (x y : Bool) :
    ComputableInPolyTime (fun q : (Formula × List Nat) × List Nat =>
      compatible q.1.1 q.1.2 q.2 (point (ends q.2) x y)) G B := by
  let data := fst G N
  let name := snd G N
  let boundary := data.snd'
  let pivot := data.fst'.fst'.prod name
  let sameBoundary := beq (neighbor_names_poly.comp pivot) boundary
  let evaluate (b : Bool) := (evalPoint_poly x y).comp
    (((BoundedPivot.phase_poly b).comp pivot).prod (ends_poly.comp boundary))
  exact allWithInput (test := fun (q : (Formula × List Nat) × List Nat) v =>
    if neighborNames q.1.1 v == q.2 then extend q.1.1 v (point (ends q.2) x y) else true)
    (fst I Ns).snd' (sameBoundary.ite (bool_or' (evaluate false) (evaluate true)) (const true))

private theorem table_poly :
    ComputableInPolyTime (fun q : (Formula × List Nat) × List Nat => table q.1.1 q.1.2 q.2) G T :=
  (compatible_poly false false).prod
    ((compatible_poly false true).prod ((compatible_poly true false).prod (compatible_poly true true)))

theorem summarize_poly :
    ComputableInPolyTime (fun q : (Formula × List Nat) × List Nat => summarize q.1.1 q.1.2 q.2) G F := by
  let empty := (listIsEmpty' N).comp (snd I Ns)
  let closed := (compatible_poly false false).ite (const (encOut := F) []) (const (encOut := F) [[]])
  exact empty.ite closed (emit_poly.comp ((ends_poly.comp (snd I Ns)).prod table_poly))

theorem output_poly : ComputableInPolyTime (fun q : Formula × List Nat => output q.1 q.2) I F :=
  listAppend' TwoTerminal.outsideRows_poly
    (flatMapWithInput (f := fun (q : Formula × List Nat) ns => summarize q.1 q.2 ns) keys_poly summarize_poly)

theorem project_poly : ComputableInPolyTime project F F :=
  output_poly.comp (id'.prod selected_poly)

def degreeTwoFirst (d : Nat) (q : CopyQuery) : Option Bool :=
  if wireDistinct q then
    (TwoTerminal.finishBinary (project (wireQuotient q))).orElse (fun _ => headFirst d q)
  else none

theorem degreeTwoFirst_exact {d : Nat} {q : CopyQuery} {b : Bool} (out : degreeTwoFirst d q = some b) :
    b = true ↔ (wiredFormula q).Satisfiable := by
  unfold degreeTwoFirst at out
  split at out
  · rename_i distinct
    apply orElse_sound _ (fun _ => headFirst_exact) out
    intro c got
    exact (TwoTerminal.finishBinary_sound got).trans
      ((project_sat _).trans (wireQuotient_exact ((wireDistinct_exact q).mp distinct)))
  · contradiction

theorem degreeTwoFirst_poly (d : Nat) : ComputableInPolyTime (degreeTwoFirst d) encCopyQuery O :=
  wireDistinct_poly.ite
    (orElse_poly (TwoTerminal.finishBinary_poly.comp (project_poly.comp wireQuotient_poly))
      (headFirst_poly d)) (const none)

theorem degreeTwoFirst_retains {d : Nat} {q : CopyQuery} {b : Bool} (old : headFirst d q = some b) :
    degreeTwoFirst d q = some b := by
  by_cases distinct : wireDistinct q = true
  · cases fast : TwoTerminal.finishBinary (project (wireQuotient q)) with
    | none => simp [degreeTwoFirst,distinct,fast,old]
    | some c =>
      have found : degreeTwoFirst d q = some c := by simp [degreeTwoFirst,distinct,fast]
      have same : c = b := Bool.eq_iff_iff.mpr ((degreeTwoFirst_exact found).trans (headFirst_exact old).symm)
      exact same ▸ found
  · simp [headFirst,distinct] at old

#print axioms project_poly
#print axioms degreeTwoFirst_exact
#print axioms degreeTwoFirst_poly
#print axioms degreeTwoFirst_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeTwoBatch
