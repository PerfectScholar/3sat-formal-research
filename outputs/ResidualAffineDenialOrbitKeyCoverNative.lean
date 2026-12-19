
import ResidualAffineDenialOrbitKeyCoverQuery
import ResidualAffineDenialOrbitPeriodReclassifyNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.KeyCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encEqn encSystem)
open AffineCoverLeaf (Query)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 20500
set_option maxHeartbeats 3800000
attribute [local irreducible] ComputableInPolyTime

private abbrev E := encEqn
private abbrev G := encSystem
private abbrev D := encList G
private abbrev W := encBits
private abbrev Ws := encList W
private abbrev T := encPair G Ws
private abbrev Ts := encList T
private abbrev Q := encPair G D
private abbrev I := encPair G (encPair T T)
private abbrev R := encPair Ws Ws
private abbrev J := encPair G Ts
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool

private theorem width_poly : ComputableInPolyTime width I U := by
  let read := length_list E
  let t := (snd G (encPair T T)).fst'.fst'
  let u := (snd G (encPair T T)).snd'.fst'
  exact unary_add' (read.comp t) (read.comp u)

attribute [local irreducible] width TwoKernels.weight in
private theorem ownMass_poly : ComputableInPolyTime ownMass I N :=
  TwoKernels.weight_poly.comp
    (width_poly.prod ((fst G (encPair T T)).prod (snd G (encPair T T)).fst'.fst'))

attribute [local irreducible] width TwoKernels.weight in
private theorem sharedUnit_poly : ComputableInPolyTime sharedUnit I N := by
  let t := (snd G (encPair T T)).fst'.fst'
  let u := (snd G (encPair T T)).snd'.fst'
  exact TwoKernels.weight_poly.comp (width_poly.prod ((fst G (encPair T T)).prod (listAppend' t u)))

private theorem fullKeys_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × List Word => fullKeys p.1.1 p.1.2 p.2)
      (encPair (encPair N N) Ws) Ws := by
  let X := encPair (encPair N N) Ws
  let src := fst X W
  let key := snd X W
  let freq := TwoKernels.frequency_poly.comp (src.snd'.prod key)
  let test := beq (binary_mul' freq src.fst'.snd') src.fst'.fst'
  let distinct := (AutarkyProfile.dedup_poly W).comp (snd (encPair N N) Ws)
  exact filterWithInput (test := fun (p : (Nat × Nat) × List Word) w =>
    TwoKernels.frequency p.2 w * p.1.2 == p.1.1) distinct test

attribute [local irreducible] fullKeys ownMass sharedUnit in
private theorem eraseWith_poly :
    ComputableInPolyTime (fun p : TwoKernels.Input × (List Word × List Word) => eraseWith p.1 p.2)
      (encPair I R) T := by
  let C := encPair I R
  let input := fst I R
  let tags := snd I R
  let words := input.snd'.fst'.snd'
  let axes := input.snd'.fst'.fst'
  let sizes := (ownMass_poly.prod sharedUnit_poly).comp input
  let keys := fullKeys_poly.comp (sizes.prod tags.snd')
  let pairs := (ComputableInPolyTime.zip W W).comp (words.prod tags.fst')
  let pair := encPair W W
  let stage := encPair C Ws
  let kept := filterWithInput (test := fun (p : (TwoKernels.Input × (List Word × List Word)) × List Word) v =>
    !p.2.contains v.2) (pairs.comp (fst C Ws))
    (bool_not.comp (contains (fst stage pair).snd' (snd stage pair).snd'))
  let retained := (map (fst W W)).comp (kept.comp ((id' (encIn := C)).prod keys))
  exact axes.prod retained

attribute [local irreducible] eraseWith TwoKernels.marked in
theorem erase_poly : ComputableInPolyTime erase I T :=
  eraseWith_poly.comp ((id' (encIn := I)).prod TwoKernels.marked_poly)

attribute [local irreducible] erase in
private theorem eraseAgainst_poly :
    ComputableInPolyTime (fun p : (Equations × Table) × Table => eraseAgainst p.1.1 p.1.2 p.2)
      (encPair (encPair G T) T) T := by
  let source := fst (encPair G T) T
  let target := snd (encPair G T) T
  let anchor := source.snd'
  exact (beq target anchor).ite target (erase_poly.comp (source.fst'.prod (target.prod anchor)))

attribute [local irreducible] eraseAgainst in
private theorem cut_poly :
    ComputableInPolyTime (fun p : Work × Table => cut p.1 p.2) (encPair J T) Ts := by
  let frame := fst (encPair J T) T
  let toErase := snd (encPair J T) T
  let anchor := frame.fst'.fst'.prod frame.snd'
  exact mapWithInput (f := fun (p : Work × Table) t => eraseAgainst p.1.1 p.2 t) (fst J T).snd'
    (eraseAgainst_poly.comp (anchor.prod toErase))

private theorem bankSize_poly : ComputableInPolyTime bankSize Ts U := by
  let value := (length_list W).comp ((flatten W).comp (map (snd G Ws)))
  exact value.of_enc_eq fun ts => by
    simp [bankSize,List.length_flatten,List.map_map,Function.comp_def]

attribute [local irreducible] cut bankSize in
private theorem offer_poly :
    ComputableInPolyTime (fun p : Work × Table => offer p.1 p.2) (encPair J T) (encOption Ts) := by
  let S := encPair (encPair J T) Ts
  let old := (fst (encPair J T) Ts).fst'.snd'
  let next := snd (encPair J T) Ts
  let smaller := unary_lt' (bankSize_poly.comp next) (bankSize_poly.comp old)
  let deploy := (optionSome Ts).comp next
  exact ((smaller.ite deploy (const none)).comp ((id' (encIn := encPair J T)).prod cut_poly)).of_enc_eq
    (fun p => by simp only [offer,Function.comp_apply,decide_eq_true_eq])

attribute [local irreducible] offer in
private theorem search_poly : ComputableInPolyTime search J (encOption Ts) :=
  findSome_poly (offer := fun p u => offer p u) (snd G Ts) offer_poly

attribute [local irreducible] search in
private theorem chosen_poly : ComputableInPolyTime chosen J Ts :=
  optionGetDWithInput search_poly (snd G Ts)

attribute [local irreducible] chosen PeriodQuotient.compress PeriodQuotient.render OrderedOverlap.compileBanks in
theorem shrink_poly : ComputableInPolyTime shrink Q Q := by
  let source := (fst G D).prod OrderedOverlap.compileBanks_poly
  let remainder := chosen_poly.comp source
  let step := PeriodQuotient.render_poly.comp PeriodQuotient.compress_poly
  let body := flatMapWithInput (f := fun (_ : Query) t => PeriodQuotient.render (PeriodQuotient.compress t))
    remainder (step.comp (snd Q T))
  exact (fst G D).prod body

#print axioms erase_poly
#print axioms shrink_poly
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.KeyCover
