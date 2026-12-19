import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedUnitGround

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.UnitGround

open SignedSharing (Form Triple encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope

set_option maxHeartbeats 1500000

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev F := encForm
private abbrev T := encTriple
private abbrev S := encPair C F
private abbrev P := encPair R R
private abbrev H := encPair R T
private abbrev O := GuardImplicationTable.encOracle

attribute [local irreducible] GuardImplicationTable.build GuardImplicationTable.vertices
  BinaryFrameMonomials.SharedProjection.clauseCheck

private theorem singleton_poly : ComputableInPolyTime (fun l : Literal Nat => [l]) L R :=
  cons' id' (const [])

theorem learn_poly : ComputableInPolyTime learn C R := by
  let header := encPair O R
  let input := fst header L
  let lit := snd header L
  let test := BinaryFrameMonomials.SharedProjection.clauseCheck_poly.comp
    (input.fst'.prod (singleton_poly.comp lit))
  let output := filterWithInput (test := fun (p : GuardImplicationTable.Oracle × Facts) l =>
    BinaryFrameMonomials.SharedProjection.clauseCheck p.1 [l]) (snd O R) test
  exact (output.comp (GuardImplicationTable.build_poly.prod GuardImplicationTable.vertices_poly)).of_enc_eq
    (fun board => by unfold learn; rfl)

theorem units_poly : ComputableInPolyTime units R C := map singleton_poly

theorem reduceClause_poly :
    ComputableInPolyTime (fun p : Facts × Facts => reduceClause p.1 p.2) P C := by
  let cfg := fst P L
  let l := snd P L
  let hitUnit := anyWithInput (test := fun (p : Facts × Facts) l => p.1.contains l)
    (snd R R) (contains cfg.fst' l)
  let neg : ComputableInPolyTime Std.Sat.Literal.negate L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  let remains := filterWithInput (test := fun (p : Facts × Facts) (l : Literal Nat) =>
    !p.1.contains (Std.Sat.Literal.negate l))
    (snd R R) (bool_not.comp (contains cfg.fst' (neg.comp l)))
  exact hitUnit.ite (const []) ((cons' id' (const [])).comp remains)

private theorem rowNames_poly : ComputableInPolyTime Pivot.rowNames T (encList N) := by
  let tail := snd N (encPair N N)
  exact cons' (fst N (encPair N N)) (cons' tail.fst' (cons' tail.snd' (const [])))

theorem touched_poly :
    ComputableInPolyTime (fun p : Facts × Triple => touched p.1 p.2) H B := by
  let data := fst H N
  let v := snd H N
  let candidates := rowNames_poly.comp (snd R T)
  exact anyWithInput (test := fun (p : Facts × Triple) x => p.1.contains (x,true) || p.1.contains (x,false))
    candidates (bool_or' (contains data.fst' (v.prod (const true)))
      (contains data.fst' (v.prod (const false))))

theorem groundRow_poly :
    ComputableInPolyTime (fun p : Facts × Triple => groundRow p.1 p.2) H C := by
  let rows := Anchors.rowCNF_poly.comp (snd R T)
  let data := fst H R
  let visit := reduceClause_poly.comp (data.fst'.prod (snd H R))
  exact flatMapWithInput (f := fun (p : Facts × Triple) r => reduceClause p.1 r) rows visit

theorem harvest_poly :
    ComputableInPolyTime (fun p : Facts × Triple => harvest p.1 p.2) H C :=
  touched_poly.ite groundRow_poly (const [])

theorem rewrite_poly :
    ComputableInPolyTime (fun p : Facts × State => rewrite p.1 p.2) (encPair R S) S := by
  let input := encPair R S
  let facts := fst R S
  let state := snd R S
  let dataB := fst input R
  let dataR := fst input T
  let units := units_poly.comp facts
  let reb := flatMapWithInput (f := fun (p : Facts × State) r => reduceClause p.1 r)
    state.fst' (reduceClause_poly.comp (dataB.fst'.prod (snd input R)))
  let extra := flatMapWithInput (f := fun (p : Facts × State) t => harvest p.1 t)
    state.snd' (harvest_poly.comp (dataR.fst'.prod (snd input T)))
  let rest := filterWithInput (test := fun (p : Facts × State) t => !touched p.1 t)
    state.snd' (bool_not.comp (touched_poly.comp (dataR.fst'.prod (snd input T))))
  exact (listAppend' (listAppend' units reb) extra).prod rest

attribute [local irreducible] learn rewrite

theorem normalize_poly : ComputableInPolyTime normalize S S := by
  let projected := (learn_poly.comp (fst C F)).prod id'
  exact (rewrite_poly.comp projected).of_enc_eq (fun s => by unfold normalize; rfl)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.UnitGround
