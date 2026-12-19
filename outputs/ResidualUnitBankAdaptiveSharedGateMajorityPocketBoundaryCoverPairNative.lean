import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundaryCoverPair

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Pair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Shortening (Lit)
open ProjectionWidth ProjectionWidth.RelativeBorder
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build_poly precedes precedes_poly)

set_option maxHeartbeats 1400000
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
private abbrev Q := encPair O (encPair R R)
private abbrev E := encPair J C

private theorem negate_poly : ComputableInPolyTime (Std.Sat.Literal.negate : Lit → Lit) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem incompatible_poly : ComputableInPolyTime incompatible Q B := by
  let env := encPair Q L
  let prior := fst env L
  have edge := precedes_poly.comp (prior.fst'.fst'.prod (prior.snd'.prod (negate_poly.comp (snd env L))))
  have right := allWithInput (test := fun (p : (Oracle × Clause Nat × Clause Nat) × Lit) (m : Lit) =>
    precedes p.1.1 p.2 m.negate) (fst Q L).snd'.snd' edge
  exact allWithInput (test := fun (p : Oracle × Clause Nat × Clause Nat) l =>
    p.2.2.all fun (m : Lit) => precedes p.1 l m.negate) (snd O (encPair R R)).fst' right

attribute [local irreducible] incompatible TwoSAT.solve

theorem extras_poly : ComputableInPolyTime extras C C :=
  filter (bool_not.comp (unary_le' (length_list L) (const 2)))

theorem scan_poly : ComputableInPolyTime scan (encPair C O) B := by
  let input := encPair C O
  let env := encPair input R
  let prior := fst env R
  have compares := incompatible_poly.comp (prior.fst'.snd'.prod (prior.snd'.prod (snd env R)))
  have inner := anyWithInput (test := fun (p : (CNF Nat × Oracle) × Clause Nat) e => incompatible (p.1.2,p.2,e))
    (fst input R).fst' compares
  exact anyWithInput (test := fun (p : CNF Nat × Oracle) d => p.1.any fun e => incompatible (p.2,d,e))
    (fst C O) inner

theorem checkWith_poly : ComputableInPolyTime checkWith (encPair C C) B := by
  unfold checkWith
  exact (TwoSAT.computableInPolyTime_solve.comp (snd C C)).ite
    (scan_poly.comp ((fst C C).prod (build_poly.comp (snd C C)))) (const true)

theorem check_poly : ComputableInPolyTime check C B :=
  checkWith_poly.comp (extras_poly.prod ForcedBatch.binary_poly)

attribute [local irreducible] check pins CNF.restrictList One.consequences

theorem certifyWith_poly : ComputableInPolyTime certifyWith E B := by
  let p := fst J C
  have args := (listAppend' p.fst'.fst' (snd J C)).prod (BoundaryCover.pins_poly.comp p.snd')
  unfold certifyWith
  exact check_poly.comp (SemanticSupport.FloodClosure.restrictList_poly.comp args)

theorem certify_poly : ComputableInPolyTime certify J B :=
  certifyWith_poly.comp (id'.prod One.consequences_poly)

attribute [local irreducible] certifyWith

set_option maxHeartbeats 2200000 in
theorem replace_poly : ComputableInPolyTime replace J C := by
  let row := snd F R
  have unchanged : ComputableInPolyTime (fun p : Frame × Clause Nat => [p.2]) J C := cons' row (const [])
  have confirmed : ComputableInPolyTime (fun q : (Frame × Clause Nat) × CNF Nat =>
      if certifyWith q then q.2 else [q.1.2]) E C :=
    certifyWith_poly.ite (snd J C) (unchanged.comp (fst J C))
  unfold replace
  exact ite_decide (unary_le' ((length_list L).comp row) (const 3)) unchanged
    (confirmed.comp (id'.prod One.consequences_poly))

theorem rewrite_poly : ComputableInPolyTime rewrite C C := by
  let ctx := encPair C F
  have fill := flatMapWithInput (f := fun (p : CNF Nat × Frame) r => replace (p.2,r)) (fst C F)
    (replace_poly.comp ((fst ctx R).snd'.prod (snd ctx R)))
  exact fill.comp (id'.prod BoundaryCover.prepare_poly)

attribute [local irreducible] PairCofactor.run SparseClosure.close rewrite One.dispatch

theorem dispatch_poly : ComputableInPolyTime dispatch C (encOption B) := by
  unfold dispatch
  exact BinaryTorsoPath.Mixed.orElse_poly (PairCofactor.run_poly.comp rewrite_poly) One.dispatch_poly

theorem run_poly : ComputableInPolyTime run (encPair K C) (encOption B) :=
  dispatch_poly.comp SparseClosure.close_poly

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Pair
