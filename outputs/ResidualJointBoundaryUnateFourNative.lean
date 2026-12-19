import ResidualJointBoundaryUnateFourEntry
import ResidualIncidenceSaturatedTwoSharedNative
import AffineConditionalSyndromeWideGridNative

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open BooleanWitnessAlgebra.Conditional.Syndrome.WideGrid (opening opening_poly)

set_option maxHeartbeats 1200000
set_option maxRecDepth 13500

attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev W := encList N
private abbrev T := encList W
private abbrev Q := encPair T T
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev X := encPair T W
private abbrev J := encPair T Q
private abbrev V := encPair T (encPair Q W)
private abbrev P := encPair R T
private abbrev O := encOption C

private theorem canon_poly : ComputableInPolyTime (fun p : Word × Word => canon p.1 p.2)
    (encPair W W) W := by
  let E := encPair W W
  exact filterWithInput (test := fun (p : Word × Word) n => p.2.contains n)
    (fst W W) (contains (fst E N).snd' (snd E N))

private theorem normalize_with_poly : ComputableInPolyTime (fun p : Word × CNF Nat => normalizeWith p.1 p.2)
    (encPair W C) T := by
  let E := encPair W C
  let word := (map (fst N B)).comp (snd E R)
  let row := canon_poly.comp ((fst E R).fst'.prod word)
  have table := mapWithInput (f := fun (p : Word × CNF Nat) (r : Clause Nat) => canon p.1 (r.map Prod.fst))
    (snd W C) row
  exact (AutarkyProfile.dedup_poly W).comp table

theorem normalized_poly : ComputableInPolyTime normalized C T :=
  normalize_with_poly.comp ((CNF.computableInPolyTime_distinctVars N).prod id')

private theorem contains_all_poly : ComputableInPolyTime (fun p : Word × Word => containsAll p.1 p.2)
    (encPair W W) B := by
  let E := encPair W W
  exact allWithInput (test := fun (p : Word × Word) n => p.2.contains n)
    (fst W W) (contains (fst E N).snd' (snd E N))

private theorem in_left_poly : ComputableInPolyTime (fun p : Word × Word => inLeft p.1 p.2)
    (encPair W W) W := by
  let E := encPair W W
  exact filterWithInput (test := fun (p : Word × Word) n => p.1.contains n)
    (snd W W) (contains (fst E N).fst' (snd E N))

private theorem out_left_poly : ComputableInPolyTime (fun p : Word × Word => outLeft p.1 p.2)
    (encPair W W) W := by
  let E := encPair W W
  exact filterWithInput (test := fun (p : Word × Word) n => !p.1.contains n)
    (snd W W) (bool_not.comp (contains (fst E N).fst' (snd E N)))

private theorem harvest_poly : ComputableInPolyTime (fun p : Table × Word => harvest p.1 p.2) X T := by
  let data := fst X W
  let row := snd X W
  let key := data.snd'.prod row
  have matching := filterWithInput (test := fun (p : Table × Word) row => containsAll p.2 row)
    (fst T W) (contains_all_poly.comp key)
  have trimmed := mapWithInput (f := fun (p : Table × Word) row => outLeft p.2 row) matching
    (out_left_poly.comp key)
  exact (AutarkyProfile.dedup_poly W).comp trimmed

private theorem rebuild_poly : ComputableInPolyTime (fun p : Table × Word => rebuild p.1 p.2) X Q := by
  let f := fst T W
  let pin := snd T W
  let anchor := (headD (encA := W) (encL := T) ([] : Word)).comp f
  let rest := out_left_poly.comp (pin.prod anchor)
  exact (harvest_poly.comp (f.prod rest)).prod harvest_poly

private theorem two_each_poly : ComputableInPolyTime (fun t : Table => t.all (fun r => r.length == 2))
    T B :=
  allWithInput (test := fun (_ : Table) r => r.length == 2) id'
    (beq ((length_list N).comp (snd T W)) (const 2))

private theorem checks_poly : ComputableInPolyTime checks V B := by
  let f := fst T (encPair Q W)
  let data := snd T (encPair Q W)
  let l := data.fst'.fst'
  let r := data.fst'.snd'
  let support := data.snd'
  have first := two_each_poly.comp l
  have second := two_each_poly.comp r
  have apart := allWithInput (test := fun (p : Validation) n => !p.2.2.contains n)
    ((ComputableInPolyTime.flatten N).comp r)
    (bool_not.comp (contains (fst V N).snd'.snd' (snd V N)))
  let row := snd V W
  let pair := (fst V W).snd'.fst'
  let args := ((fst V W).snd'.snd').prod row
  have cover := allWithInput (test := fun (p : Validation) row =>
      p.2.1.1.contains (inLeft p.2.2 row) && p.2.1.2.contains (outLeft p.2.2 row))
    f (bool_and' (contains pair.fst' (in_left_poly.comp args)) (contains pair.snd' (out_left_poly.comp args)))
  let count := unary_to_binary.comp (length_list W)
  have size := beq (count.comp f) (binary_mul' (count.comp l) (count.comp r))
  unfold checks
  exact bool_and' (bool_and' (bool_and' (bool_and' first second) apart) cover) size

private theorem validate_poly : ComputableInPolyTime (fun p : Table × Split => validate p.1 p.2) J B := by
  let split := snd T Q
  exact checks_poly.comp ((fst T Q).prod (split.prod ((ComputableInPolyTime.flatten N).comp split.fst')))

private theorem trial_poly : ComputableInPolyTime (fun p : Table × Word => trial p.1 p.2) X (encOption Q) := by
  have finish := validate_poly.ite ((optionSome Q).comp (snd T Q)) (const none)
  exact finish.comp ((fst T W).prod rebuild_poly)

theorem discover_poly : ComputableInPolyTime discover T (encOption Q) := by
  let first := headD (encA := W) (encL := T) ([] : Word)
  unfold discover
  exact findSome_poly (offer := trial) ((PairProjectionSupport.lists_poly N 2).comp first) trial_poly

private theorem negate_poly : ComputableInPolyTime (fun l : Literal Nat => (l.1,!l.2)) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem coherent_poly : ComputableInPolyTime coherent R B := by
  exact allWithInput (test := fun (ls : Clause Nat) l => !ls.contains (l.1,!l.2))
    id' (bool_not.comp (contains (fst R L) (negate_poly.comp (snd R L))))

theorem sign_at_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => signAt p.1 p.2)
    (encPair R N) B := by
  let E := encPair R N
  let found := findWithInput (test := fun (p : Clause Nat × Nat) l => l.1 == p.2)
    (fst R N) (beq (snd E L).fst' (fst E L).snd')
  let fallback := (snd R N).prod (const (encOut := B) false)
  exact (snd N B).comp (optionGetDWithInput found fallback)

private theorem sign_row_poly : ComputableInPolyTime
    (fun p : Clause Nat × Word => p.2.map (fun v => (v,signAt p.1 v))) (encPair R W) R := by
  let E := encPair R W
  let v := snd E N
  let atV := sign_at_poly.comp ((fst E N).fst'.prod v)
  exact mapWithInput (f := fun (p : Clause Nat × Word) v => (v,signAt p.1 v))
    (snd R W) (v.prod atV)

theorem signed_poly : ComputableInPolyTime (fun p : Clause Nat × Table => signed p.1 p.2) P C := by
  exact mapWithInput (f := fun (p : Pack) r => r.map (fun v => (v,signAt p.1 v)))
    (snd R T) (sign_row_poly.comp ((fst P W).fst'.prod (snd P W)))

private abbrev NamedPack := encPair N P
private abbrev NamedEmit := encPair N (encPair R Q)

private theorem emit_at_poly : ComputableInPolyTime
    (fun p : Nat × (Clause Nat × Split) => emitAt p.1 p.2.1 p.2.2) NamedEmit C := by
  let ls := (snd N (encPair R Q)).fst'
  let sides := (snd N (encPair R Q)).snd'
  have left := signed_poly.comp (ls.prod sides.fst')
  have right := signed_poly.comp (ls.prod sides.snd')
  exact TwoShared.selector_poly.comp ((fst N (encPair R Q)).prod (left.prod right))

private theorem gate_poly : ComputableInPolyTime (fun p : Pack => gate p.1 p.2) P B := by
  let rows := snd R T
  let unate := coherent_poly.comp (fst R T)
  let nonempty := bool_not.comp ((listIsEmpty' W).comp rows)
  let widths := allWithInput (test := fun (_ : Pack) r => r.length == 4)
    rows (beq ((length_list N).comp (snd P W)) (const 4))
  exact bool_and' (bool_and' unate nonempty) widths

attribute [local irreducible] discover emitAt gate in
theorem dispatch_at_poly : ComputableInPolyTime (fun d : Nat × Pack => dispatchAt d.1 d.2) NamedPack O := by
  let p := snd N P
  let ctx := fst NamedPack Q
  have input := ctx.fst'.prod (ctx.snd'.fst'.prod (snd NamedPack Q))
  have run := optionMapWithInput (f := fun (d : Nat × Pack) s => emitAt d.1 d.2.1 s)
    (discover_poly.comp p.snd') (emit_at_poly.comp input)
  exact (gate_poly.comp p).ite run (const none)

attribute [local irreducible] dispatchAt in
theorem dispatch_poly : ComputableInPolyTime dispatch P O := by
  unfold dispatch
  exact dispatch_at_poly.comp ((opening_poly.comp (fst R T)).prod id')

private theorem prepare_poly : ComputableInPolyTime prepare C P :=
  (ComputableInPolyTime.flatten L).prod normalized_poly

attribute [local irreducible] dispatchAt prepare in
theorem compile_at_poly : ComputableInPolyTime (fun d : Nat × CNF Nat => compileAt d.1 d.2)
    (encPair N C) O := by
  unfold compileAt
  exact dispatch_at_poly.comp ((fst N C).prod (prepare_poly.comp (snd N C)))

attribute [local irreducible] compileAt opening in
theorem compile_poly : ComputableInPolyTime compile C O := by
  unfold compile selectorName
  exact compile_at_poly.comp ((opening_poly.comp (ComputableInPolyTime.flatten L)).prod id')

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour
