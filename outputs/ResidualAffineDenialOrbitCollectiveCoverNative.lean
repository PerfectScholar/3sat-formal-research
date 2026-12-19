import ResidualAffineDenialOrbitCollectiveCoverQuery
import ResidualAffineDenialOrbitKeyCoverNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.CollectiveCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encEqn encSystem)
open AffineCoverLeaf (Query)
open OrderedOverlap (Matrix pairCoversAt pairCovers covers)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
  (present_poly)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 22000
set_option maxHeartbeats 4800000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev D := encList G
private abbrev W := encBits
private abbrev Ws := encList W
private abbrev T := encPair G Ws
private abbrev Ts := encList T
private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev U := encUnary
private abbrev M := encPair N (encPair Ns (encList Ns))
private abbrev F := encPair (encPair G G) W
private abbrev J := encPair G Ts
private abbrev Q := encPair G D

private theorem pairAt_poly :
    ComputableInPolyTime (fun p : (Matrix × Nat) × Nat => pairCoversAt p.1.1 p.1.2 p.2)
      (encPair (encPair M U) U) B := by
  let outer := fst (encPair M U) U
  let inner := snd (encPair M U) U
  let li := OrderedOverlap.loss_poly.comp (outer.fst'.prod inner)
  let lj := OrderedOverlap.loss_poly.comp outer
  exact binary_le' (binary_add' outer.fst'.fst' OrderedOverlap.pair_poly) (binary_add' lj li)

private theorem pairCovers_poly : ComputableInPolyTime pairCovers M B := by
  let j := snd M U
  let upto := unary_range' j
  let row := anyWithInput (test := fun (p : Matrix × Nat) i => pairCoversAt p.1 p.2 i) upto pairAt_poly
  let indices := unary_range' ((length_list N).comp (snd N (encPair Ns (encList Ns))).fst')
  exact anyWithInput (test := fun m j => (List.range j).any (pairCoversAt m j)) indices row

attribute [local irreducible] OrderedOverlap.tally pairCovers in
theorem covers_poly : ComputableInPolyTime covers M B :=
  bool_or' (beq OrderedOverlap.tally_poly (const (some false))) pairCovers_poly

private theorem restrictedWith_poly :
    ComputableInPolyTime (fun p : Table × (List Word × List Word) => restrictWith p.1 p.2)
      (encPair T (encPair Ws Ws)) T := by
  let Tags := encPair Ws Ws
  let C := encPair T Tags
  let PairCode := encPair W W
  let tags := snd T Tags
  let src := fst T Tags
  let pairs := (ComputableInPolyTime.zip W W).comp (src.snd'.prod tags.snd')
  let h := listHeadDWithInput tags.fst' (const (encOut := W) [])
  let keep := filterWithInput
    (test := fun (p : Table × (List Word × List Word)) x => p.2.1.headD [] == x.2) pairs
    (beq (h.comp (fst C PairCode)) (snd C PairCode).snd')
  exact src.fst'.prod ((map (fst W W)).comp keep)

attribute [local irreducible] restrictWith TwoKernels.marked in
private theorem restrict_poly : ComputableInPolyTime (fun p : Fiber × Table => restrict p.1 p.2)
    (encPair F T) T := by
  let f := fst F T
  let t := snd F T
  let single := cons' f.snd' (const (encOut := Ws) [])
  let input := f.fst'.fst'.prod ((f.fst'.snd'.prod single).prod t)
  exact restrictedWith_poly.comp (t.prod (TwoKernels.marked_poly.comp input))

theorem conditioned_poly : ComputableInPolyTime conditioned F G := by
  let p := id' (encIn := F)
  let pins := TwoKernels.pinned_poly.comp (p.fst'.snd'.prod p.snd')
  exact listAppend' p.fst'.fst' pins

attribute [local irreducible] restrict conditioned OrderedOverlap.matrix in
theorem bill_poly : ComputableInPolyTime bill (encPair F Ts) M := by
  let tables := mapWithInput (f := fun (p : Fiber × List Table) t => restrict p.1 t) (snd F Ts)
    (restrict_poly.comp ((fst (encPair F Ts) T).fst'.prod (snd (encPair F Ts) T)))
  exact OrderedOverlap.matrix_poly.comp ((conditioned_poly.comp (fst F Ts)).prod tables)

theorem certified_poly : ComputableInPolyTime certified (encPair F Ts) B :=
  covers_poly.comp bill_poly

private abbrev Note := encOption G
private abbrev Notes := encList Note

private theorem ones_poly :
    ComputableInPolyTime (fun p : List Word × Nat => AffineComplement.ones p.1 p.2)
      (encPair Ws U) N := by
  let ctx := fst (encPair Ws U) W
  let word := snd (encPair Ws U) W
  let on := listGetDWithInput (bitsToList.comp word) ctx.snd' false
  let ones := filterWithInput (test := fun (p : List Word × Nat) w => PeriodQuotient.bit w p.2)
    (fst Ws U) on
  exact unary_to_binary.comp ((length_list W).comp ones)

private theorem recover_poly : ComputableInPolyTime AffineComplement.recover T W := by
  let width := (length_list encEqn).comp (fst G Ws)
  let ctx := fst T U
  let limit := binary_two_pow.comp (unary_sub' (width.comp ctx) (const 1))
  let amount := ones_poly.comp (ctx.snd'.prod (snd T U))
  exact mapToBitsWithInput
    (f := fun (t : Table) i => decide (AffineComplement.ones t.2 i < 2^(t.1.length-1)))
    (unary_range' width) (binary_lt' amount limit)

attribute [local irreducible] AffineComplement.recover in
private theorem complement_poly : ComputableInPolyTime AffineComplement.complement T Note := by
  let key := fst G Ws
  let entries := snd G Ws
  let count := unary_to_binary.comp ((length_list W).comp entries)
  let cap := binary_two_pow.comp ((length_list encEqn).comp key)
  let full := beq count cap
  let one := beq (binary_add' count (const 1)) cap
  let pin := TwoKernels.pinned_poly.comp (key.prod recover_poly)
  exact (listIsEmpty' W |>.comp entries).ite (const (some []))
    (full.ite (const (encOut := Note) (some [⟨[],true⟩])) (one.ite ((optionSome G).comp pin) (const none)))

attribute [local irreducible] restrict conditioned PeriodQuotient.render in
theorem localQuery_poly :
    ComputableInPolyTime AffineComplement.localQuery (encPair F T) Q :=
  (conditioned_poly.comp (fst F T)).prod (PeriodQuotient.render_poly.comp restrict_poly)

attribute [local irreducible] Cells.chart Cells.occupied in
theorem table_poly : ComputableInPolyTime AffineComplement.table Q T := by
  let C := encPair Q G
  let key := snd Q G
  let q := fst Q G
  let full := Cells.occupied_poly.comp (q.fst'.prod (key.prod q.snd'))
  exact (key.prod full).comp ((id' (encIn := Q)).prod Cells.chart_poly)

attribute [local irreducible] PeriodQuotient.compress AffineComplement.table AffineComplement.localQuery in
theorem affinePrepare_poly : ComputableInPolyTime AffineComplement.prepare (encPair F T) T :=
  PeriodQuotient.compress_poly.comp (table_poly.comp localQuery_poly)

attribute [local irreducible] AffineComplement.complement AffineComplement.prepare in
theorem affineLearn_poly : ComputableInPolyTime AffineComplement.learn (encPair F T) Note :=
  complement_poly.comp affinePrepare_poly

attribute [local irreducible] AffineComplement.learn in
private theorem notes_poly : ComputableInPolyTime AffineComplement.notes (encPair F Ts) Notes :=
  mapWithInput (f := fun (p : Fiber × List Table) t => AffineComplement.learn (p.1,t)) (snd F Ts)
    (affineLearn_poly.comp ((fst (encPair F Ts) T).fst'.prod (snd (encPair F Ts) T)))

private theorem augment_poly : ComputableInPolyTime AffineComplement.augment (encPair G Notes) G := by
  let collect := (flatten encEqn).comp (present_poly G)
  exact listAppend' (fst G Notes) (collect.comp (snd G Notes))

attribute [local irreducible] AffineComplement.augment in
private theorem conclude_poly : ComputableInPolyTime AffineComplement.conclude (encPair G Notes) (encOption B) := by
  let solve := XORSAT.computableInPolyTime_solve.comp augment_poly
  let all := allWithInput (test := fun (_ : Equations × List (Option Equations)) x => x.isSome)
    (snd G Notes) (optionIsSome (snd (encPair G Notes) Note))
  exact solve.ite (all.ite (const (some true)) (const none)) (const (some false))

attribute [local irreducible] AffineComplement.conclude AffineComplement.notes conditioned in
theorem affineRun_poly : ComputableInPolyTime AffineComplement.run (encPair F Ts) (encOption B) :=
  conclude_poly.comp ((conditioned_poly.comp (fst F Ts)).prod notes_poly)

attribute [local irreducible] AffineComplement.run in
private theorem affineRefutes_poly : ComputableInPolyTime AffineComplement.refutes (encPair F Ts) B :=
  beq affineRun_poly (const (some false))

private theorem witnesses_poly :
    ComputableInPolyTime (fun p : Work × Table => witnesses p.1 p.2) (encPair J T) Ts := by
  let C := encPair J T
  let cur := (fst C T).snd'
  let witness := snd C T
  exact filterWithInput (test := fun (p : Work × Table) u => u != p.2) (fst J T).snd'
    (bool_not.comp (beq witness cur))

attribute [local irreducible] AffineComplement.refutes certified in
theorem checkUsing_poly (useAffine : Bool) : ComputableInPolyTime (checkUsing useAffine) (encPair F Ts) B := by
  cases useAffine with
  | false => exact certified_poly
  | true => exact bool_or' affineRefutes_poly certified_poly

attribute [local irreducible] witnesses in
private theorem testWith_poly {verify : CoverTest}
    (check_poly : ComputableInPolyTime verify (encPair F Ts) B) :
    ComputableInPolyTime (fun p : (Work × Table) × Word => testWith verify p.1.1 p.1.2 p.2)
      (encPair (encPair J T) W) B := by
  let outer := fst (encPair J T) W
  let w := snd (encPair J T) W
  let fiber := (outer.fst'.fst'.prod outer.snd'.fst').prod w
  exact check_poly.comp (fiber.prod (witnesses_poly.comp outer))

attribute [local irreducible] testWith in
private theorem retainWith_poly {verify : CoverTest}
    (check_poly : ComputableInPolyTime verify (encPair F Ts) B) :
    ComputableInPolyTime (fun p : Work × Table => retainWith verify p.1 p.2) (encPair J T) T := by
  let table := snd J T
  let keep := filterWithInput (test := fun (p : Work × Table) w => !testWith verify p.1 p.2 w)
    table.snd' (bool_not.comp (testWith_poly check_poly))
  exact table.fst'.prod keep

private theorem replace_poly :
    ComputableInPolyTime (fun p : List Table × Table × Table => replace p.1 p.2.1 p.2.2)
      (encPair Ts (encPair T T)) Ts := by
  let C := encPair Ts (encPair T T)
  let p := fst C T
  let t := snd C T
  let body := (beq t p.snd'.fst').ite p.snd'.snd' t
  exact mapWithInput (f := fun (p : List Table × Table × Table) t => if t == p.2.1 then p.2.2 else t)
    (fst Ts (encPair T T)) body

attribute [local irreducible] retainWith replace in
private theorem offerWith_poly {verify : CoverTest}
    (check_poly : ComputableInPolyTime verify (encPair F Ts) B) :
    ComputableInPolyTime (fun p : Work × Table => offerWith verify p.1 p.2) (encPair J T) (encOption Ts) := by
  let old := (fst (encPair J T) T).snd'
  let updated := snd (encPair J T) T
  let shorter := unary_lt' ((length_list W).comp updated.snd') ((length_list W).comp old.snd')
  let out := replace_poly.comp ((fst (encPair J T) T).fst'.snd'.prod (old.prod updated))
  let step := shorter.ite ((optionSome Ts).comp out) (const none)
  exact (step.comp ((id' (encIn := encPair J T)).prod (retainWith_poly check_poly))).of_enc_eq
    (fun p => by simp only [offerWith,Function.comp_apply,decide_eq_true_eq])

attribute [local irreducible] offerWith in
theorem searchWith_poly {verify : CoverTest}
    (check_poly : ComputableInPolyTime verify (encPair F Ts) B) : ComputableInPolyTime (searchWith verify) J (encOption Ts) :=
  findSome_poly (offer := fun p t => offerWith verify p t) (snd G Ts) (offerWith_poly check_poly)

attribute [local irreducible] searchWith KeyCover.shrink PeriodQuotient.render OrderedOverlap.compileBanks in
theorem shrinkWith_poly {verify : CoverTest}
    (check_poly : ComputableInPolyTime verify (encPair F Ts) B) : ComputableInPolyTime (shrinkWith verify) Q Q := by
  let compiled := (fst G D).prod OrderedOverlap.compileBanks_poly
  let hit := (searchWith_poly check_poly).comp compiled
  let render := flatMapWithInput (f := fun (_ : Query × List Table) t => PeriodQuotient.render t)
    (snd Q Ts) (PeriodQuotient.render_poly.comp (snd (encPair Q Ts) T))
  let result := optionElimWithInput (body := fun (_ : Query) ts => ts.flatMap PeriodQuotient.render)
    hit KeyCover.shrink_poly.snd' render
  exact ((fst G D).prod result).of_enc_eq (fun q => by
    simp only [shrinkWith,Function.comp_apply]
    cases searchWith verify (q.1,OrderedOverlap.compileBanks q) <;> rfl)

theorem searchUsing_poly (useAffine : Bool) : ComputableInPolyTime (searchUsing useAffine) J (encOption Ts) :=
  searchWith_poly (checkUsing_poly useAffine)

theorem shrinkUsing_poly (useAffine : Bool) : ComputableInPolyTime (shrinkUsing useAffine) Q Q :=
  shrinkWith_poly (checkUsing_poly useAffine)

#print axioms covers_poly
#print axioms certified_poly
#print axioms affineLearn_poly
#print axioms affineRun_poly
#print axioms shrinkWith_poly
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.CollectiveCover
