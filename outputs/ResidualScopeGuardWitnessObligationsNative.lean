import ResidualScopeGuardWitnessObligations
import ResidualScopeGuardImplicationTableNative
import ResidualScopeGuardWitnessBatchNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Obligations

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardImplicationTable (encRows vertices_poly graph_poly collect_poly path_poly)

set_option maxHeartbeats 1200000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev I := encPair C Ns
private abbrev G := encPair (encPair Ns encRows) R
private abbrev GU := encPair G N
private abbrev GLit := encPair G L
private abbrev GR := encPair G R
private abbrev GC := encPair G C

private theorem frame_poly : ComputableInPolyTime frame C C :=
  filter (unary_le' (length_list L) (const 2))

private theorem exterior_poly : ComputableInPolyTime exterior I R := by
  let p := fst I L
  have ls := vertices_poly.comp (fst C Ns)
  exact filterWithInput (test := fun (p : Input) l => !p.2.contains l.1) ls
    (bool_not.comp (contains p.snd' (snd I L).fst'))

theorem context_poly : ComputableInPolyTime context I G := by
  have f := frame_poly.comp (fst C Ns)
  exact ((snd C Ns).prod (collect_poly.comp (graph_poly.comp f))).prod exterior_poly

private theorem reach_poly : ComputableInPolyTime (fun p : (Context × Nat) × Literal Nat => reach p.1.1 p.1.2 p.2)
    (encPair GU L) B := by
  let ctx := fst GU L
  exact path_poly.comp (ctx.fst'.fst'.snd'.prod ((ctx.snd'.prod (const true)).prod (snd GU L)))

private theorem blocked_poly : ComputableInPolyTime (fun p : Context × Nat => blocked p.1 p.2) GU B :=
  reach_poly.comp (id'.prod ((snd G N).prod (const false)))

private theorem exits_poly : ComputableInPolyTime (fun p : Context × Nat => exits p.1 p.2) GU R :=
  filterWithInput (test := fun (p : Context × Nat) l => reach p.1 p.2 l) (fst G N).snd' reach_poly

private theorem inside_poly : ComputableInPolyTime (fun p : Context × Literal Nat => p.1.1.1.contains p.2.1) GLit B :=
  contains (fst G L).fst'.fst' (snd G L).fst'

private theorem backward_poly : ComputableInPolyTime (fun p : Context × Literal Nat => backward p.1 p.2) GLit B :=
  bool_and' inside_poly (bool_not.comp (snd G L).snd')

private theorem candidate_poly : ComputableInPolyTime (fun p : (Context × Nat) × Literal Nat => candidate p.1.1 p.1.2 p.2)
    (encPair GU L) B :=
  bool_and' (bool_not.comp (backward_poly.comp ((fst GU L).fst'.prod (snd GU L)))) reach_poly

private theorem covered_poly : ComputableInPolyTime (fun p : Context × Clause Nat => covered p.1 p.2) GR B := by
  let p := fst GR L
  let l := snd GR L
  let H := encPair GR L
  let Q := encPair H L
  let q := fst H L
  let cur := snd H L
  have target := candidate_poly.comp ((q.fst'.fst'.prod q.snd'.fst').prod cur)
  have mate := anyWithInput (test := fun (p : (Context × Clause Nat) × Literal Nat) m => candidate p.1.1 p.2.1 m)
    p.snd' (show ComputableInPolyTime (fun x : ((Context × Clause Nat) × Literal Nat) × Literal Nat =>
      candidate x.1.1.1 x.1.2.1 x.2) Q B from target)
  have allowed := bool_or' (blocked_poly.comp (p.fst'.prod l.fst')) mate
  exact anyWithInput (test := fun (p : Context × Clause Nat) l =>
    backward p.1 l && (blocked p.1 l.1 || p.2.any (candidate p.1 l.1)))
    (snd G R) (bool_and' (backward_poly.comp (p.fst'.prod l)) allowed)

private theorem keep_poly : ComputableInPolyTime (fun p : Context × Clause Nat => keep p.1 p.2) GR B :=
  bool_not.comp (anyWithInput (test := fun (p : Context × Clause Nat) l => backward p.1 l)
    (snd G R) (backward_poly.comp ((fst GR L).fst'.prod (snd GR L))))

private theorem check_poly : ComputableInPolyTime (fun p : Context × Clause Nat => check p.1 p.2) GR B :=
  bool_or' keep_poly covered_poly

private theorem menu_poly : ComputableInPolyTime (fun p : Context × Literal Nat => menu p.1 p.2) GLit C := by
  let args := (fst G L).prod (snd G L).fst'
  have unitRow : ComputableInPolyTime (fun l : Literal Nat => [l]) L R := cons' id' (const [])
  have output := (map unitRow).comp (exits_poly.comp args)
  have keepOne : ComputableInPolyTime (fun p : Context × Literal Nat => [[p.2]]) GLit C :=
    cons' (unitRow.comp (snd G L)) (const [])
  exact inside_poly.ite ((blocked_poly.comp args).ite (const [[]]) output) keepOne

private theorem expand_poly : ComputableInPolyTime (fun p : Context × Clause Nat => expand p.1 p.2) GR C := by
  have count := (length_list L).comp (snd G R)
  have take (n : Nat) : ComputableInPolyTime (fun p : Context × Clause Nat => menu p.1 (p.2.getD n (0,false))) GR C :=
    menu_poly.comp ((fst G R).prod ((EUThreeSAT.computableInPolyTime_literalAt n).comp (snd G R)))
  have two := CrossingProjection.resolve_poly.comp ((take 0).prod (take 1))
  have rest := CrossingProjection.resolve_poly.comp ((take 1).prod (take 2))
  have three := CrossingProjection.resolve_poly.comp ((take 0).prod rest)
  exact (beq count (const 0)).ite (const [[]]) ((beq count (const 1)).ite (take 0) ((beq count (const 2)).ite two three))

theorem emit_poly : ComputableInPolyTime emit GC C := by
  let args := (fst GC R).fst'.prod (snd GC R)
  have kept := filterWithInput (test := fun (p : Context × CNF Nat) r => keep p.1 r)
    (snd G C) (keep_poly.comp args)
  exact flatMapWithInput (f := fun (p : Context × CNF Nat) r => expand p.1 r) kept (expand_poly.comp args)

theorem finish_poly : ComputableInPolyTime finish GC (encOption C) := by
  have narrow : ComputableInPolyTime widthOK C B := computableInPolyTime_all_length_le 3
  have safe := allWithInput (test := fun (p : Context × CNF Nat) r => check p.1 r)
    (snd G C) (check_poly.comp ((fst GC R).fst'.prod (snd GC R)))
  exact (bool_and' (narrow.comp (snd G C)) safe).ite ((optionSome C).comp emit_poly) (const none)

theorem project_poly : ComputableInPolyTime project I (encOption C) := finish_poly.comp (context_poly.prod (fst C Ns))

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Obligations
