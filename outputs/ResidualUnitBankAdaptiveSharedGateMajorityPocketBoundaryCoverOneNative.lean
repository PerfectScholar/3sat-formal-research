import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundaryCoverOne

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.One

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Shortening (Lit)
open ProjectionWidth ProjectionWidth.RelativeBorder
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build_poly precedes precedes_poly)

set_option maxHeartbeats 1250000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev K := encList N
private abbrev O := encOracle
private abbrev F := encPair C (encPair O C)
private abbrev J := encPair F R
private abbrev Q := encPair C C
private abbrev E := encPair J C

private theorem negate_poly : ComputableInPolyTime (Std.Sat.Literal.negate : Lit → Lit) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem excluded_poly : ComputableInPolyTime excluded (encPair O R) B := by
  let pol := encPair O R
  let lit := snd pol L
  exact allWithInput (test := fun (p : Oracle × Clause Nat) l => precedes p.1 l l.negate)
    (snd O R) (precedes_poly.comp ((fst pol L).fst'.prod (lit.prod (negate_poly.comp lit))))

attribute [local irreducible] excluded TwoSAT.solve

private theorem scan_poly : ComputableInPolyTime (fun p : CNF Nat × Oracle => p.1.any (fun d => excluded (p.2,d)))
    (encPair C O) B := by
  let env := encPair C O
  exact anyWithInput (test := fun (p : CNF Nat × Oracle) d => excluded (p.2,d))
    (fst C O) (excluded_poly.comp ((fst env R).snd'.prod (snd env R)))

theorem checkWith_poly : ComputableInPolyTime checkWith Q B := by
  unfold checkWith
  exact (TwoSAT.computableInPolyTime_solve.comp (snd C C)).ite
    (scan_poly.comp ((fst C C).prod (build_poly.comp (snd C C)))) (const true)

theorem check_poly : ComputableInPolyTime check C B :=
  checkWith_poly.comp (id'.prod ForcedBatch.binary_poly)

attribute [local irreducible] check covers pins CNF.restrictList

theorem consequences_poly : ComputableInPolyTime consequences J C := by
  let p := fst J R
  have test := BoundaryCover.covers_poly.comp (p.fst'.snd'.fst'.prod (p.snd'.prod (snd J R)))
  exact filterWithInput (test := fun (p : Frame × Clause Nat) d => covers (p.1.oracle,p.2,d))
    (fst F R).snd'.snd' test

theorem certifyWith_poly : ComputableInPolyTime certifyWith E B := by
  let p := fst J C
  have args := (listAppend' p.fst'.fst' (snd J C)).prod (BoundaryCover.pins_poly.comp p.snd')
  unfold certifyWith
  exact check_poly.comp (SemanticSupport.FloodClosure.restrictList_poly.comp args)

theorem certify_poly : ComputableInPolyTime certify J B :=
  certifyWith_poly.comp (id'.prod consequences_poly)

attribute [local irreducible] certifyWith consequences

set_option maxHeartbeats 2200000 in
theorem replace_poly : ComputableInPolyTime replace J C := by
  let row := snd F R
  have unchanged : ComputableInPolyTime (fun p : Frame × Clause Nat => [p.2]) J C := cons' row (const [])
  have confirmed : ComputableInPolyTime (fun q : (Frame × Clause Nat) × CNF Nat =>
      if certifyWith q then q.2 else [q.1.2]) E C :=
    certifyWith_poly.ite (snd J C) (unchanged.comp (fst J C))
  unfold replace
  exact ite_decide (unary_le' ((length_list L).comp row) (const 3)) unchanged
    (confirmed.comp (id'.prod consequences_poly))

theorem rewrite_poly : ComputableInPolyTime rewrite C C := by
  let ctx := encPair C F
  have fill := flatMapWithInput (f := fun (p : CNF Nat × Frame) r => replace (p.2,r)) (fst C F)
    (replace_poly.comp ((fst ctx R).snd'.prod (snd ctx R)))
  exact fill.comp (id'.prod BoundaryCover.prepare_poly)

attribute [local irreducible] PairCofactor.run SparseClosure.close rewrite BoundaryCover.rewrite BoundarySelector.rewrite

theorem dispatch_poly : ComputableInPolyTime dispatch C (encOption B) := by
  unfold dispatch
  exact BinaryTorsoPath.Mixed.orElse_poly (PairCofactor.run_poly.comp rewrite_poly)
    (BinaryTorsoPath.Mixed.orElse_poly (PairCofactor.run_poly.comp BoundaryCover.rewrite_poly)
       (PairCofactor.run_poly.comp BoundarySelector.rewrite_poly))

theorem run_poly : ComputableInPolyTime run (encPair K C) (encOption B) :=
  dispatch_poly.comp SparseClosure.close_poly

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.One
