import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundaryCover

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Shortening (Lit)
open ProjectionWidth ProjectionWidth.RelativeBorder
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build_poly precedes precedes_poly)
open AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Entry (short_poly)

set_option maxHeartbeats 1000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev K := encList N
private abbrev O := encOracle
private abbrev Q := encPair O (encPair R R)
private abbrev RR := encPair R R
private abbrev F := encPair C (encPair O C)
private abbrev J := encPair F R

private theorem negate_poly : ComputableInPolyTime (Std.Sat.Literal.negate : Lit → Lit) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem covers_poly : ComputableInPolyTime covers Q B := by
  let e := encPair Q L
  let oracle := (fst Q L).fst'
  let src := snd Q L
  have dead := precedes_poly.comp (oracle.prod (src.prod (negate_poly.comp src)))
  have edge := precedes_poly.comp (((fst e L).fst'.fst').prod ((fst e L).snd'.prod (snd e L)))
  have witnesses := anyWithInput (test := fun (p : (Oracle × Clause Nat × Clause Nat) × Lit) d =>
    precedes p.1.1 p.2 d) (fst Q L).snd'.snd' edge
  exact allWithInput (test := fun (p : Oracle × Clause Nat × Clause Nat) l =>
    precedes p.1 l l.negate || p.2.2.any (precedes p.1 l)) (snd O RR).fst' (bool_or' dead witnesses)

theorem catalogue_poly : ComputableInPolyTime catalogue K C :=
  (PairProjectionSupport.lists_poly L 3).comp PairProjectionSupport.alphabet_poly

theorem pins_poly : ComputableInPolyTime pins R R := map negate_poly

theorem usable_poly : ComputableInPolyTime usable RR B := by
  have added : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => [p.2]) RR C := cons' (snd R R) (const [])
  have residual := SemanticSupport.FloodClosure.restrictList_poly.comp (added.prod (pins_poly.comp (fst R R)))
  have noRows : ComputableInPolyTime (fun f : CNF Nat => f.isEmpty) C B := by
    apply (beq (length_list R) (const (encOut := encUnary) 0)).of_enc_eq
    rintro (_ | _) <;> rfl
  exact bool_and' (bool_not.comp (noRows.comp residual)) (BinaryCells.binary_poly.comp residual)

theorem useful_poly : ComputableInPolyTime (fun p : Oracle × CNF Nat × Clause Nat => useful p.1 p.2.1 p.2.2)
    (encPair O (encPair C R)) C := by
  let input := encPair O (encPair C R)
  let where_ := fst input R
  let pair := where_.snd'.snd'.prod (snd input R)
  have covered := covers_poly.comp (where_.fst'.prod pair)
  exact filterWithInput (test := fun (p : Oracle × CNF Nat × Clause Nat) d => covers (p.1,p.2.2,d) && usable (p.2.2,d))
    (snd O (encPair C R)).fst' (bool_and' covered (usable_poly.comp pair))

theorem prepare_poly : ComputableInPolyTime prepare C F := by
  have b : ComputableInPolyTime BinaryClauseMinimum.background C C := filter short_poly
  have pool := catalogue_poly.comp (CNF.computableInPolyTime_distinctVars N)
  exact ((fst C C).prod ((build_poly.comp (fst C C)).prod (snd C C))).comp (b.prod pool)

private theorem kept_poly : ComputableInPolyTime (fun p : Frame × Clause Nat => useful p.1.oracle p.1.pool p.2) J C := by
  let f := fst F R
  exact useful_poly.comp (f.snd'.fst'.prod (f.snd'.snd'.prod (snd F R)))

attribute [local irreducible] useful pins ClauseRefutation.refutes

set_option maxHeartbeats 2200000 in
theorem replace_poly : ComputableInPolyTime replace J C := by
  let p := fst J C
  let learned := snd J C
  let row := snd F R
  have unchanged : ComputableInPolyTime (fun p : Frame × Clause Nat => [p.2]) J C := cons' row (const [])
  have reverse : ComputableInPolyTime (fun q : (Frame × Clause Nat) × CNF Nat =>
      ClauseRefutation.refutes (q.1.1.binary ++ q.2) (pins q.1.2)) (encPair J C) B :=
    ClauseRefutation.refutes_poly.comp
    ((listAppend' p.fst'.fst' learned).prod (pins_poly.comp p.snd'))
  have confirmed : ComputableInPolyTime (fun q : (Frame × Clause Nat) × CNF Nat =>
      if ClauseRefutation.refutes (q.1.1.binary ++ q.2) (pins q.1.2) then q.2 else [q.1.2]) (encPair J C) C :=
    reverse.ite learned (unchanged.comp p)
  unfold replace
  exact ite_decide (unary_le' ((length_list L).comp row) (const 3)) unchanged
    (confirmed.comp (id'.prod kept_poly))

theorem rewrite_poly : ComputableInPolyTime rewrite C C := by
  let ctx := encPair C F
  have fill := flatMapWithInput (f := fun (p : CNF Nat × Frame) r => replace (p.2,r)) (fst C F)
    (replace_poly.comp ((fst ctx R).snd'.prod (snd ctx R)))
  exact fill.comp (id'.prod prepare_poly)

attribute [local irreducible] PairCofactor.run BoundarySelector.run SparseClosure.close rewrite

theorem run_poly : ComputableInPolyTime run (encPair K C) (encOption B) := by
  unfold run
  exact BinaryTorsoPath.Mixed.orElse_poly (PairCofactor.run_poly.comp (rewrite_poly.comp SparseClosure.close_poly))
    BoundarySelector.run_poly

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover
