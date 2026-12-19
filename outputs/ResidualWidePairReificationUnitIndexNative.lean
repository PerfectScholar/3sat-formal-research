import ResidualWidePairReificationUnitIndex
import ResidualWidePairReificationConditioningNative

namespace CanonicalResidual.WidePairSupport.Reification.Conditioning.UnitIndex

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoClauseConsequences (denial)
open TwoWideBinaryClosure.Cached (Lit)

set_option maxHeartbeats 2300000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev D := GuardImplicationTable.encRows
private abbrev K := encPair R D
private abbrev G := encList (encPair L L)
private abbrev OB := encOption B
private abbrev Query := encPair C R

private theorem value_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => value p.1 p.2)
    (encPair R N) OB := by
  let input := encPair R N
  let root := fst input L
  let item := snd input L
  let found := findWithInput (test := fun (p : Clause Nat × Nat) l => l.1 == p.2)
    (fst R N) (beq item.fst' root.snd')
  exact optionMapWithInput (f := fun (_ : Clause Nat × Nat) (l : Lit) => l.2) found item.snd'

private theorem pinned_poly : ComputableInPolyTime (fun p : Clause Nat × Lit => pinned p.1 p.2)
    (encPair R L) B := by
  let item := snd R L
  exact beq (value_poly.comp ((fst R L).prod item.fst')) ((optionSome B).comp item.snd')

private theorem free_poly : ComputableInPolyTime (fun p : Clause Nat × Lit => free p.1 p.2)
    (encPair R L) B := by
  let test := value_poly.comp ((fst R L).prod (snd R L).fst')
  refine (beq test (const (encOut := OB) none)).of_enc_eq ?_
  rintro ⟨pins,l⟩
  change B (free pins l) = B (value pins l.1 == none)
  unfold free
  cases value pins l.1 <;> rfl

private theorem trueNames_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => trueNames p.1 p.2)
    (encPair R R) R := by
  let input := encPair R R
  exact filterWithInput (test := fun (p : Clause Nat × Clause Nat) l => pinned p.2 l)
    (fst R R) (pinned_poly.comp ((fst input L).snd'.prod (snd input L)))

private theorem freeNames_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => freeNames p.1 p.2)
    (encPair R R) R := by
  let input := encPair R R
  exact filterWithInput (test := fun (p : Clause Nat × Clause Nat) l => free p.2 l)
    (fst R R) (free_poly.comp ((fst input L).snd'.prod (snd input L)))

private theorem fresh_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => fresh p.1 p.2)
    (encPair R R) R := by
  let input := encPair R R
  exact filterWithInput (test := fun (p : Clause Nat × Clause Nat) l => !p.1.contains l)
    (snd R R) (bool_not.comp (contains (fst input L).fst' (snd input L)))

private theorem negate_poly : ComputableInPolyTime (fun l : Lit => l.negate) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private abbrev RowInput := Clause Nat × (Clause Nat × Clause Nat) × Clause Nat × Lit
private abbrev RowTape := encPair R (encPair (encPair R R) (encPair R L))

private theorem scanRow_poly : ComputableInPolyTime (fun p : RowInput =>
    scanRow p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) RowTape R := by
  let pins := fst R (encPair (encPair R R) (encPair R L))
  let rest := snd R (encPair (encPair R R) (encPair R L))
  let neighbors := rest.snd'.fst'
  let l := rest.snd'.snd'
  let pinnedResult := (map negate_poly).comp (fresh_poly.comp (neighbors.prod rest.fst'.snd'))
  have freeResult : ComputableInPolyTime (fun p : RowInput =>
      (fresh p.2.2.1 p.2.1.1).map (fun _ => p.2.2.2.negate)) RowTape R :=
    mapWithInput (f := fun (p : RowInput) (_ : Lit) => p.2.2.2.negate)
      (fresh_poly.comp (neighbors.prod rest.fst'.fst')) (negate_poly.comp (fst RowTape L).snd'.snd'.snd')
  exact ite' (pinned_poly.comp (pins.prod l)) pinnedResult
    (ite' (free_poly.comp (pins.prod l)) freeResult (const []))

theorem scan_poly : ComputableInPolyTime (fun p : Cache × Clause Nat => scan p.1 p.2) (encPair K R) R := by
  let cacheInput := fst K R
  let pins := snd K R
  let scopeQuery := cacheInput.fst'.prod pins
  let names := (trueNames_poly.prod freeNames_poly).comp scopeQuery
  let shared := cacheInput.prod (pins.prod names)
  let sharedTape := encPair K (encPair R (encPair R R))
  let entry := encPair L R
  let root := fst sharedTape entry
  let row := snd sharedTape entry
  let run := scanRow_poly.comp (root.snd'.fst'.prod (root.snd'.snd'.prod (row.snd'.prod row.fst')))
  have rows := flatMapWithInput (f := fun (p : Cache × Clause Nat × Clause Nat × Clause Nat) (row : Lit × Clause Nat) =>
    scanRow p.2.1 p.2.2.1 p.2.2.2 row.2 row.1) (fst K (encPair R (encPair R R))).snd' run
  exact rows.comp shared

theorem cache_poly : ComputableInPolyTime cache C K := by
  let ctx := encPair C R
  let domain := encPair ctx G
  let scope := (fst ctx G).snd'
  let closed := WidePairSupport.close_poly
  let adjacency := WidePairSupport.adjacency_poly.comp (scope.prod closed)
  exact (scope.prod adjacency).comp ((snd B domain).comp WidePairSupport.prepare_poly)

theorem replay_poly : ComputableInPolyTime (fun p : Cache × (CNF Nat × Clause Nat) => replay p.1 p.2)
    (encPair K Query) C := by
  have flip : ComputableInPolyTime denial R R := map negate_poly
  let query := snd K Query
  let pins := flip.comp query.snd'
  let core := SemanticSupport.FloodClosure.restrictList_poly.comp (query.fst'.prod pins)
  let extras := scan_poly.comp ((fst K Query).prod pins)
  let units := listAppend' (WidePairSupport.sourceUnits_poly.comp core) extras
  exact SemanticSupport.FloodClosure.restrictList_poly.comp (core.prod units)

theorem inspectWith_poly : ComputableInPolyTime (fun p : Cache × (CNF Nat × Clause Nat) => inspectWith p.1 p.2)
    (encPair K Query) OB := by
  let raw := Capacity.inspect_poly.comp (ConditionalCapacity.residual_poly.comp (snd K Query))
  let next := Capacity.inspect_poly.comp replay_poly
  let keep := (optionSome B).comp (snd (encPair K Query) B)
  refine (optionElimWithInput (body := fun (_ : Cache × (CNF Nat × Clause Nat)) b => some b)
    raw next keep).of_enc_eq ?_
  rintro ⟨table,f,q⟩
  let old := Capacity.inspect (ConditionalCapacity.residual f q)
  let after := Capacity.inspect (replay table (f,q))
  change OB (old.orElse fun _ => after) = OB (old.elim after some)
  cases old <;> rfl

private abbrev Bundle := (Cache × CNF Nat) × CNF Nat
private abbrev BundleTape := encPair (encPair K C) C

attribute [local irreducible] inspectWith

private theorem inspectFromCache_poly : ComputableInPolyTime inspectFromCache BundleTape (encList OB) := by
  let root := (fst BundleTape R).fst'
  let query := root.snd'.prod (snd BundleTape R)
  have run : ComputableInPolyTime (fun p : Bundle × Clause Nat => inspectWith p.1.1.1 (p.1.1.2,p.2))
      (encPair BundleTape R) OB := inspectWith_poly.comp (root.fst'.prod query)
  unfold inspectFromCache
  exact mapWithInput (encA := R) (encB := OB)
    (f := fun (p : Bundle) q => inspectWith p.1.1 (p.1.2,q)) (snd (encPair K C) C) run

attribute [local irreducible] inspectFromCache cache

theorem inspectBatch_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => inspectBatch p.1 p.2)
    (encPair C C) (encList OB) := by
  let original := fst C C
  have shared : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => ((cache p.1,p.1),p.2))
      (encPair C C) BundleTape := ((cache_poly.comp original).prod original).prod (snd C C)
  unfold inspectBatch
  exact inspectFromCache_poly.comp shared

end CanonicalResidual.WidePairSupport.Reification.Conditioning.UnitIndex
