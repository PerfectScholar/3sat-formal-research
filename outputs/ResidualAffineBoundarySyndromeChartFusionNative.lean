import ResidualAffineBoundarySyndromeChartFusionDirections

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem Equations)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open BinaryTorsoPath.TwoCut.ScopedFlips (Scope words bit tabulate)

set_option maxHeartbeats 1700000

private abbrev U := encUnary
private abbrev G := encSystem
private abbrev B := encBool
private abbrev W := encPair B (encPair B B)
private abbrev H := encPair (encPair B B) (encPair B B)
private abbrev T := encPair H H
private abbrev Sc := encPair encNat (encPair encNat encNat)
private abbrev Ss := encList Sc
private abbrev V := encPair Sc T
private abbrev Vs := encList V
private abbrev X := encPair V U
private abbrev Opt := encPair U V
private abbrev Y := encPair (encPair U U) V
private abbrev PairData := encPair G (encPair V V)
private abbrev Candidate := encPair PairData Sc
private abbrev Read := encPair Candidate W
private abbrev ScopeData := encPair G Ss
private abbrev FindScope := encPair ScopeData (encPair V V)
private abbrev Partner := encPair (encPair ScopeData V) Vs
private abbrev Whole := encPair ScopeData Vs
private abbrev Q := encPair G encCNF

attribute [local irreducible] hit in
theorem positive_poly : ComputableInPolyTime
    (fun p : ((Equations × (Entry × Entry)) × Scope) × Observation => positive p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
    Read B := by
  let x := fst Candidate W
  let w := snd Candidate W
  let l := x.fst'.snd'.fst'
  let r := x.fst'.snd'.snd'
  let arg := x.fst'.fst'
  let y := x.snd'
  let time := hit_poly true
  exact bool_or' (time.comp (((arg.prod l).prod y).prod w)) (time.comp (((arg.prod r).prod y).prod w))

private theorem bit_poly :
    ComputableInPolyTime (fun p : ObservationTable × Observation => bit p.1 p.2) (encPair T W) B := of_finite _

attribute [local irreducible] compatible in
theorem neither_poly : ComputableInPolyTime
    (fun p : ((Equations × (Entry × Entry)) × Scope) × Observation => neither p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
    Read B := by
  let i := encPair Read W
  let ctx := fst i W
  let base := ctx.fst'
  let u := ctx.snd'
  let v := snd i W
  let l := base.fst'.fst'.snd'.fst'
  let r := base.fst'.fst'.snd'.snd'
  let target := base.fst'.snd'
  let w := base.snd'
  let F := base.fst'.fst'.fst'
  let compatible := compatible_poly.comp ((F.prod (l.fst'.prod (r.fst'.prod target))).prod (u.prod (v.prod w)))
  let offL := bool_not.comp (bit_poly.comp (l.snd'.prod u))
  let offR := bool_not.comp (bit_poly.comp (r.snd'.prod v))
  have inner := anyWithInput
    (test := fun (p : (((Equations × (Entry × Entry)) × Scope) × Observation) × Observation) v =>
      !bit p.1.1.1.2.1.2 p.2 && !bit p.1.1.1.2.2.2 v &&
        Prune.compatible p.1.1.1.1 (p.1.1.1.2.1.1,p.1.1.1.2.2.1,p.1.1.2) (p.2,v,p.1.2))
    (const (encIn := i) (encOut := encList W) words) (bool_and' (bool_and' offL offR) compatible)
  exact anyWithInput (test := fun (p : ((Equations × (Entry × Entry)) × Scope) × Observation) u =>
    words.any fun v => !bit p.1.1.2.1.2 u && !bit p.1.1.2.2.2 v &&
      Prune.compatible p.1.1.1 (p.1.1.2.1.1,p.1.1.2.2.1,p.1.2) (u,v,p.2))
    (const (encIn := Read) (encOut := encList W) words) inner

attribute [local irreducible] positive neither in
theorem fits_poly : ComputableInPolyTime
    (fun p : (Equations × (Entry × Entry)) × Scope => fits p.1.1 p.1.2.1 p.1.2.2 p.2) Candidate B := by
  exact allWithInput (test := fun (p : (Equations × (Entry × Entry)) × Scope) w =>
      !(positive p.1.1 p.1.2.1 p.1.2.2 p.2 w && neither p.1.1 p.1.2.1 p.1.2.2 p.2 w))
    (const (encOut := encList W) words) (bool_not.comp (bool_and' positive_poly neither_poly))

attribute [local irreducible] positive in
theorem combine_poly : ComputableInPolyTime
    (fun p : (Equations × (Entry × Entry)) × Scope => combine p.1.1 p.1.2.1 p.1.2.2 p.2) Candidate V := by
  let atWord (w : Observation) := positive_poly.comp (id'.prod (const w))
  let body := (((atWord (false,false,false)).prod (atWord (false,false,true))).prod
    ((atWord (false,true,false)).prod (atWord (false,true,true)))).prod
    (((atWord (true,false,false)).prod (atWord (true,false,true))).prod
      ((atWord (true,true,false)).prod (atWord (true,true,true))))
  exact ((snd PairData Sc).prod body).of_enc_eq (fun p => by simp only [combine,tabulate,Function.comp_apply])

attribute [local irreducible] fits combine encPair encList ComputableInPolyTime in
theorem fuse_poly : ComputableInPolyTime
    (fun p : (Equations × List Scope) × (Entry × Entry) => fuse p.1.1 p.1.2 p.2.1 p.2.2) FindScope (encOption V) := by
  let q := fst FindScope Sc
  let packed := (q.fst'.fst'.prod q.snd').prod (snd FindScope Sc)
  let found := findWithInput
    (test := fun (p : (Equations × List Scope) × (Entry × Entry)) t => fits p.1.1 p.2.1 p.2.2 t)
    (fst ScopeData (encPair V V)).snd' (fits_poly.comp packed)
  have run := optionMapWithInput (f := fun (p : (Equations × List Scope) × (Entry × Entry)) t =>
    combine p.1.1 p.2.1 p.2.2 t) found (combine_poly.comp packed)
  exact run.of_enc_eq (fun p => by unfold fuse; cases p.1.2.find? (fits p.1.1 p.2.1 p.2.2) <;> rfl)

attribute [local irreducible] fuse in
theorem right_poly : ComputableInPolyTime
    (fun p : ((Equations × List Scope) × Entry) × List Entry => right p.1.1.1 p.1.1.2 p.1.2 p.2)
    Partner (encOption Opt) := by
  let q := fst Partner X
  let r := snd Partner X
  let args := q.fst'.fst'.prod (q.fst'.snd'.prod r.fst')
  let check := fuse_poly.comp args
  let m := encPair Partner X
  let out := ((fst m V).snd'.snd').prod (snd m V)
  have offer := optionMapWithInput (f := fun (p : (((Equations × List Scope) × Entry) × List Entry) × Indexed) z =>
      (p.2.2,z)) check out
  exact findSome_poly ((zipIdx V).comp (snd (encPair ScopeData V) Vs)) offer

attribute [local irreducible] right in
theorem atLeft_poly : ComputableInPolyTime
    (fun p : ((Equations × List Scope) × List Entry) × Indexed => atLeft p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair Whole X) (encOption Y) := by
  let q := fst Whole X
  let a := snd Whole X
  let start := unary_add' a.snd' (const 1)
  let suffix := listDropWithInput q.snd' start
  let found := right_poly.comp ((q.fst'.prod a.fst').prod suffix)
  let first := (fst (encPair Whole X) Opt).snd'.snd'
  let result := snd (encPair Whole X) Opt
  exact optionMapWithInput
    (f := fun (p : ((Equations × List Scope) × List Entry) × Indexed) z => ((p.2.2,z.1),z.2))
    found ((first.prod result.fst').prod result.snd')

theorem pick_poly : ComputableInPolyTime
    (fun p : (Equations × List Scope) × List Entry => pick p.1.1 p.1.2 p.2) Whole (encOption Y) :=
  findSome_poly ((zipIdx V).comp (snd ScopeData Vs)) atLeft_poly

theorem withoutPair_poly : ComputableInPolyTime
    (fun p : List Entry × (Nat × Nat) => withoutPair p.1 p.2.1 p.2.2) (encPair Vs (encPair U U)) Vs := by
  let xs := fst Vs (encPair U U)
  let ij := snd Vs (encPair U U)
  let tail := listDropWithInput xs (unary_add' ij.fst' (const 1))
  exact listAppend' (listTakeWithInput xs ij.fst')
    (listAppend' (listTakeWithInput tail ij.snd') (listDropWithInput tail (unary_add' ij.snd' (const 1))))

attribute [local irreducible] pick withoutPair encPair encList ComputableInPolyTime in
theorem step_poly : ComputableInPolyTime
    (fun p : (Equations × List Scope) × List Entry => step p.1.1 p.1.2 p.2) Whole Vs := by
  let p := fst Whole Y
  let result := snd Whole Y
  let taken := withoutPair_poly.comp (p.snd'.prod result.fst')
  have next := cons' result.snd' taken
  have program := optionElimWithInput (body := fun (p : (Equations × List Scope) × List Entry) result =>
    result.2 :: withoutPair p.2 result.1.1 result.1.2) pick_poly (snd ScopeData Vs) next
  exact program.of_enc_eq (fun p => by unfold step; cases pick p.1.1 p.1.2 p.2 <;> rfl)

private theorem entry_size (e : Entry) : (V e).length = 2 * (Sc e.1).length + 41 := by
  simp only [V,T,H,length_encPair,encBool_apply,List.length_singleton]

private theorem step_growth (p : (Equations × List Scope) × List Entry) (es : List Entry) :
    (Vs (step p.1.1 p.1.2 es)).length ≤ (Vs es).length + (4*(Whole p).length+83) := by
  cases h : pick p.1.1 p.1.2 es with
  | none =>
    have same : step p.1.1 p.1.2 es = es := (step_fixed_iff ..).mpr h
    rw [same]
    omega
  | some entry =>
    obtain ⟨l,r,_,_,fused⟩ := pick_spec h
    obtain ⟨s,listed,_,eq⟩ := fuse_spec fused
    have name : (Sc s).length ≤ (Whole p).length :=
      ((length_le_encList_of_mem Sc listed).trans (length_le_encPair_right G Ss p.1)).trans
        (length_le_encPair_left ScopeData Vs p)
    have eqName : entry.2.1 = s := by rw [eq]; rfl
    have row := entry_size entry.2
    rw [eqName] at row
    have left := length_encList_sublist V (withoutPair_sublist es entry.1.1 entry.1.2)
    change (Vs (withoutPair es entry.1.1 entry.1.2)).length ≤ (Vs es).length at left
    simp only [step,h,Option.elim_some]
    change (encList V (entry.2 :: withoutPair es entry.1.1 entry.1.2)).length ≤ _
    simp only [encList_cons,List.length_append,length_frame]
    simp only [Vs] at left ⊢
    omega

private theorem replay (F : Equations) (ss : List Scope) (es source : List Entry) :
    source.foldl (fun acc _ => step F ss acc) es = (step F ss)^[source.length] es := by
  induction source generalizing es with
  | nil => rfl
  | cons e rest ih =>
    rw [List.foldl_cons,ih,List.length_cons,Function.iterate_succ_apply]

attribute [local irreducible] step close in
theorem close_poly : ComputableInPolyTime
    (fun p : (Equations × List Scope) × List Entry => close p.1.1 p.1.2 p.2) Whole Vs := by
  let b := encPair Whole Vs
  let ctx := fst b V
  have update : ComputableInPolyTime
      (fun p : (((Equations × List Scope) × List Entry) × List Entry) × Entry =>
        step p.1.1.1.1 p.1.1.1.2 p.1.2) (encPair b V) Vs :=
    step_poly.comp (ctx.fst'.fst'.prod ctx.snd')
  have scan : ComputableInPolyTime
      (fun p : (Equations × List Scope) × List Entry => p.2.foldl (fun acc _ => step p.1.1 p.1.2 acc) p.2)
      Whole Vs := by
    refine foldlWithInput_of_bounded_growth (encA := V) (encL := Vs) (encB := Vs)
      (list := Prod.snd) (step := fun (p : (Equations × List Scope) × List Entry) acc _ => step p.1.1 p.1.2 acc)
      (growth := fun p => 4*(Whole p).length+83) (snd ScopeData Vs)
      ⟨snd ScopeData Vs,update,inferInstance,inferInstance⟩
      ⟨((PolyBounded.const 4).mul PolyBounded.self).add (.const 83),?_⟩
    intro p acc _ _
    exact step_growth p acc
  exact scan.of_enc_eq (fun p => by rw [replay,close])

attribute [local irreducible] close catalog Normalize.observations in
theorem observations_poly : ComputableInPolyTime observations Q Vs := by
  have prepared : ComputableInPolyTime
      (fun q : State => ((q.1,catalog q),Normalize.observations q)) Q Whole :=
    ((fst G encCNF).prod catalog_poly).prod Normalize.observations_poly
  exact close_poly.comp prepared

attribute [local irreducible] observations entryRows Repair.directions in
theorem directions_poly : ComputableInPolyTime directions Q G := by
  let outside := Repair.directions_poly.comp ((fst G encCNF).prod uncovered_poly)
  let active := flatMapWithInput (f := fun (_ : State) e => entryRows e) observations_poly
    (entryRows_poly.comp (snd Q V))
  exact listAppend' outside active

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion
