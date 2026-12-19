import ResidualPhaseRelativeBorderPortChainRowChoiceSolve
import ResidualPhaseChoicePairNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.RowPair

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.CSP (encTable computableInPolyTime_tableRows)

private abbrev B := encBool
private abbrev V := encNat
private abbrev W := encList B
private abbrev L := encPair V B
private abbrev U := encUnary
private abbrev O := encOption B
private abbrev C := encConstraint encTable V
private abbrev E := encodeTables
private abbrev F := encCNF
private abbrev I := encPair C U
private abbrev J := encPair W U
private abbrev P := encPair F E
private abbrev X := encPair U L
private abbrev G := encPair (encList L) U
private abbrev A := ProjectedPins.encPins
private abbrev H := encPair A X
private abbrev K := encList (encPair X X)
private abbrev S := encPair (encList G) K

set_option maxHeartbeats 1500000

private theorem rawRows_poly : ComputableInPolyTime (fun t : IndexedTable => t.1.rel.rows.zipIdx)
    I (encList J) :=
  (zipIdx W).comp (computableInPolyTime_tableRows.comp (encConstraint_rel_polyTime (fst C U)))

private theorem label_poly : ComputableInPolyTime (fun w : List Bool × Nat => (w.2,true)) J L :=
  (unary_to_binary.comp (snd W U)).prod (const true)

theorem domain_poly : ComputableInPolyTime domain I G :=
  ((map label_poly).comp rawRows_poly).prod (snd C U)

theorem entries_poly : ComputableInPolyTime entries I (encList H) := by
  let t := fst I J
  let row := snd I J
  have words := encConstraint_scope_polyTime t.fst'
  have pins := (ComputableInPolyTime.zip V B).comp (words.prod row.fst')
  have key := t.snd'.prod (label_poly.comp row)
  exact mapWithInput (f := fun (t : IndexedTable) (w : List Bool × Nat) =>
    (t.1.scope.zip w.1,(t.2,(w.2,true)))) rawRows_poly (pins.prod key)

theorem pool_poly : ComputableInPolyTime pool E (encList H) := by
  refine ((flatten H).comp ((map entries_poly).comp (zipIdx C))).of_enc_eq ?_
  intro f
  simp [pool,List.flatten_eq_flatMap,List.flatMap_map]

attribute [local irreducible] ProjectedPins.viable

theorem relation_poly : ComputableInPolyTime (fun p : CNF Nat × List Entry => relation p.1 p.2)
    (encPair F (encList H)) K := by
  let input := encPair F (encList H)
  let scan := encPair input H
  let run := fst scan H
  let target := snd scan H
  have setup : ComputableInPolyTime
      (fun p : ((CNF Nat × List Entry) × Entry) × Entry => (p.1.1.1,p.1.2.1++p.2.1))
      (encPair scan H) (encPair F A) :=
    run.fst'.fst'.prod (listAppend' run.snd'.fst' target.fst')
  have pass : ComputableInPolyTime (fun p : ((CNF Nat × List Entry) × Entry) × Entry =>
      ProjectedPins.viable p.1.1.1 (p.1.2.1++p.2.1)) (encPair scan H) encBool :=
    ProjectedPins.viable_poly.comp setup
  have keeping : ComputableInPolyTime (fun p : (CNF Nat × List Entry) × Entry =>
      p.1.2.filter (fun r => ProjectedPins.viable p.1.1 (p.2.1++r.1))) scan (encList H) :=
    filterWithInput (test := fun (p : (CNF Nat × List Entry) × Entry) (r : Entry) =>
      ProjectedPins.viable p.1.1 (p.2.1++r.1)) (fst input H).snd' pass
  have links : ComputableInPolyTime (fun p : (CNF Nat × List Entry) × Entry =>
      (p.1.2.filter (fun r => ProjectedPins.viable p.1.1 (p.2.1++r.1))).map (fun r => (p.2.2,r.2))) scan K :=
    mapWithInput (f := fun (p : (CNF Nat × List Entry) × Entry) r => (p.2.2,r.2))
      keeping (run.snd'.snd'.prod target.snd')
  exact flatMapWithInput (f := fun (p : CNF Nat × List Entry) a =>
    (p.2.filter (fun b => ProjectedPins.viable p.1 (a.1++b.1))).map (fun b => (a.2,b.2)))
    (snd F (encList H)) links

attribute [local irreducible] pool relation

theorem compile_poly : ComputableInPolyTime compile P S := by
  have tables := snd F E
  have domains := (map domain_poly).comp ((zipIdx C).comp tables)
  have data : ComputableInPolyTime (fun p : Framed => (p.1,pool p.2)) P (encPair F (encList H)) :=
    (fst F E).prod (pool_poly.comp tables)
  have out := domains.prod (relation_poly.comp data)
  exact out.of_enc_eq (fun _ => rfl)

attribute [local irreducible] compile

theorem execute_poly : ComputableInPolyTime execute P O := by
  have answer := ChoicePair.decideResidual_poly.comp (ChoicePair.sweep_poly.comp compile_poly)
  have negate := bool_not.comp (snd P B)
  have convert := optionMapWithInput (f := fun (_ : Framed) b => !b) answer negate
  exact (TwoSAT.computableInPolyTime_solve.comp (fst F E)).ite convert (const (some false))

attribute [local irreducible] execute BinaryInterface.screen

theorem inspect_poly : ComputableInPolyTime inspect P O := by
  have found := (optionSome B).comp (snd P B)
  exact BinaryInterface.screen_poly.optionElimWithInput (body := fun _ b => some b) execute_poly found

attribute [local irreducible] inspect BinaryInterface.prepare BinaryExact.direct BinaryExact.fallback

theorem onMiss_poly : ComputableInPolyTime onMiss E O := by
  have inspected := inspect_poly.comp BinaryInterface.prepare_poly
  have found := (optionSome B).comp (snd E B)
  exact inspected.optionElimWithInput (body := fun _ b => some b) BinaryExact.fallback_poly found

theorem decideTables_poly : ComputableInPolyTime decideTables E O := by
  have found := (optionSome B).comp (snd E B)
  exact BinaryExact.direct_poly.optionElimWithInput (body := fun _ b => some b) onMiss_poly found

theorem solve_poly : ComputableInPolyTime solve encodeNet O :=
  narrow_poly.ite (decideTables_poly.comp BinaryExact.unlifted_poly) (const none)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.RowPair
