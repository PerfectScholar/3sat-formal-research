import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundarySelector

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundarySelector

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Shortening (Lit)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build_poly precedes precedes_poly)
open AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Entry (short_poly)

set_option maxHeartbeats 720000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev K := encList N
private abbrev O := encOracle
private abbrev Q := encPair O R
private abbrev W := encPair N (encPair O O)
private abbrev X := encPair W R
private abbrev Ws := encList W
private abbrev D := encPair Ws R

private theorem discard_poly : ComputableInPolyTime BinaryClauseMinimum.discard Q B := by
  let E := encPair Q L
  let ctx := fst E L
  let l := ctx.snd'
  let t := snd E L
  have neg : ComputableInPolyTime (Std.Sat.Literal.negate : Lit → Lit) L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  have query : ComputableInPolyTime (fun p : (Oracle × Clause Nat) × Lit × Lit =>
      precedes p.1.1 p.2.1.negate p.2.2) (encPair Q (encPair L L)) B := by
    let f := fst Q (encPair L L)
    let pair := snd Q (encPair L L)
    exact precedes_poly.comp (f.fst'.prod ((neg.comp pair.fst').prod pair.snd'))
  have arranged := query.comp (ctx.fst'.prod (l.prod t))
  have inner := anyWithInput (test := fun (p : (Oracle × Clause Nat) × Lit) s => precedes p.1.1 p.2.negate s)
    (fst Q L).snd' arranged
  have outer := anyWithInput (test := fun (p : Oracle × Clause Nat) (s : Lit) => p.2.any fun t => precedes p.1 s.negate t)
    (snd O R) inner
  exact bool_or' (fst O R).fst' outer

private theorem emit_poly : ComputableInPolyTime (fun p : Oracle × Clause Nat => BinaryClauseMinimum.emit p.1 p.2) Q C :=
  (short_poly.comp (snd O R)).ite (cons' (snd O R) (const []))
    (discard_poly.ite (const []) (cons' BinaryClauseMinimum.trim_poly (const [])))

theorem prepare_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => prepare p.1 p.2) (encPair C N) W := by
  let v := snd C N
  let f := fst C N
  have restrict (b : Bool) := build_poly.comp (TwoTerminal.restrict_poly.comp (f.prod (v.prod (const b))))
  exact v.prod ((restrict false).prod (restrict true))

theorem branch_poly (b : Bool) : ComputableInPolyTime (fun p : View × Clause Nat => branch p b) X C := by
  let v := (fst W R).fst'
  have restriction := TwoTerminal.restrict_poly.comp ((cons' (snd W R) (const [])).prod (v.prod (const b)))
  have oracle : ComputableInPolyTime (fun p : View × Clause Nat => if b then p.1.2.2 else p.1.2.1) X O := by
    cases b
    · exact (fst W R).snd'.fst'
    · exact (fst W R).snd'.snd'
  exact flatMapWithInput (f := fun (p : View × Clause Nat) r =>
    BinaryClauseMinimum.emit (if b then p.1.2.2 else p.1.2.1) r) restriction
    (emit_poly.comp ((oracle.comp (fst X R)).prod (snd X R)))

theorem allowed_poly : ComputableInPolyTime allowed X B :=
  bool_and' (BinaryCells.binary_poly.comp (branch_poly false)) (BinaryCells.binary_poly.comp (branch_poly true))

theorem wrap_poly (b : Bool) : ComputableInPolyTime (fun p : View × Clause Nat => wrap p b) X C := by
  let earlier := fst X R
  let guard := earlier.fst'.fst'.prod (const (encOut := B) (!b))
  exact mapWithInput (f := fun (p : View × Clause Nat) r => (p.1.1,!b) :: r)
    (branch_poly b) (cons' guard (snd X R))

theorem splice_poly : ComputableInPolyTime splice X C := listAppend' (wrap_poly false) (wrap_poly true)

theorem views_poly : ComputableInPolyTime views C Ws := by
  let pair := encPair C C
  have background : ComputableInPolyTime BinaryClauseMinimum.background C C := filter short_poly
  have made := mapWithInput (f := fun (p : CNF Nat × CNF Nat) v => prepare p.2 v)
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C C))
    (prepare_poly.comp ((fst pair N).snd'.prod (snd pair N)))
  exact made.comp (id'.prod background)

theorem pick_poly : ComputableInPolyTime pick D (encOption W) :=
  findWithInput (test := fun (p : List View × Clause Nat) t => allowed (t,p.2)) (fst Ws R)
    (allowed_poly.comp ((snd D W).prod (fst D W).snd'))

theorem replace_poly : ComputableInPolyTime replace D C := by
  let row := snd Ws R
  have unchanged := cons' row (const [])
  have chosen := optionElimWithInput (body := fun (p : List View × Clause Nat) t => splice (t,p.2)) pick_poly unchanged
    (splice_poly.comp ((snd D W).prod (fst D W).snd'))
  exact ite_decide (unary_le' ((length_list L).comp row) (const 3)) unchanged chosen

theorem rewrite_poly : ComputableInPolyTime rewrite C C := by
  let pair := encPair C Ws
  have fill := flatMapWithInput (f := fun (p : CNF Nat × List View) r => replace (p.2,r)) (fst C Ws)
    (replace_poly.comp ((fst pair R).snd'.prod (snd pair R)))
  exact fill.comp (id'.prod views_poly)

theorem run_poly : ComputableInPolyTime run (encPair K C) (encOption B) :=
  PairCofactor.run_poly.comp (rewrite_poly.comp SparseClosure.close_poly)

attribute [local irreducible] run SparseClosure.answer cofactor

set_option maxHeartbeats 2400000 in
theorem answer_poly : ComputableInPolyTime answer (encPair C (encPair L L)) (encOption B) := by
  have probe : ComputableInPolyTime (fun p : CNF Nat × Pair => run ([],cofactor p.1 p.2))
      (encPair C (encPair L L)) (encOption B) :=
    run_poly.comp ((const (encOut := K) []).prod PairCofactor.cofactor_poly)
  unfold answer
  exact BinaryTorsoPath.Mixed.orElse_poly probe SparseClosure.answer_poly

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundarySelector
