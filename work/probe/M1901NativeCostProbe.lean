import ResidualColourNeighbourhoodBoundaryNAECoupledAutarkyInference

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.CoupledAutarky

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime CappedCut
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.Hardness (source_shape source_exact)

set_option maxRecDepth 21700
set_option maxHeartbeats 700000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev V := encList N
private abbrev Q := encPair C N
private abbrev D := encPair Q N

private theorem overlap_poly :
    ComputableInPolyTime (fun p : (Formula × Nat) × Nat => overlap p.1.1 p.1.2 p.2) D C := by
  let ctx := fst D R
  let names := (map (fst N B)).comp (snd D R)
  let hit := bool_and' (contains names ctx.fst'.snd') (contains names ctx.snd')
  exact filterWithInput (test := fun (p : (Formula × Nat) × Nat) r => carries p.1.2 r && carries p.2 r)
    (fst Q N).fst'.fst' hit

private theorem rich_poly :
    ComputableInPolyTime (fun p : (Formula × Nat) × Nat => rich p.1.1 p.1.2 p.2) D B := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp overlap_poly
  let count := (length_list_binary N).comp names
  exact bool_and' (binary_lt' (fst Q N).snd' (snd Q N)) (binary_lt' (const 3) count)

theorem propose_poly : ComputableInPolyTime propose C V := by
  let names := CNF.computableInPolyTime_distinctVars N
  let find := anyWithInput (test := fun (p : Formula × Nat) y => rich p.1 p.2 y)
    (names.comp (fst C N)) rich_poly
  exact filterWithInput (test := fun (f : Formula) x => f.distinctVars.any (rich f x)) names find

theorem inferred_reduce_poly : ComputableInPolyTime inferredReduce C C :=
  GuidedAutarky.reduce_poly.comp (id'.prod propose_poly)


#print axioms inferred_reduce_poly
end CanonicalResidual.NAE.LowOccurrence.NeutralWires.CoupledAutarky
