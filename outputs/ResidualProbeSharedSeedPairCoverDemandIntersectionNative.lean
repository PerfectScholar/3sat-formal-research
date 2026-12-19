import ResidualProbeSharedSeedPairCoverDemandIntersectionPlan
import ResidualProbeSharedSeedPairCoverSharedDemandNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CoverSeparator (Plan)
open TwinQuotient (WeightedQuery)
open CoverAdditive (Factor)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev R := encPair B Ns
private abbrev Keys := encList R
private abbrev Price := encPair (encList (encPair Ns N)) N
private abbrev F := encPair Ns Price
private abbrev P := encPair (encPair Ns Es) (encList F)
private abbrev W := encPair (encPair Es Es) N
private abbrev T := encPair Ns (encList (encPair Ns N))
private abbrev Net := encList T
private abbrev A := encPair Keys Ns
private abbrev AR := encPair A R
private abbrev WP := encPair W P
private abbrev Job := encPair WP Ns
private abbrev Prepared := encPair Job Keys

set_option maxHeartbeats 1500000

private theorem shares_poly : ComputableInPolyTime (fun p : List Nat × Requirement => shares p.1 p.2)
    (encPair Ns R) B := by
  let pair := encPair Ns R
  have present := allWithInput (test := fun (p : List Nat × Requirement) x => p.2.2.contains x)
    (fst Ns R) (contains (fst pair N).snd'.snd' (snd pair N))
  exact bool_and' (bool_not.comp (snd Ns R).fst') present

private theorem bridge_poly : ComputableInPolyTime bridge Keys N := by
  have length := unary_to_binary.comp (length_list R)
  exact binary_add' (SharedDemand.original_poly.comp length) (const 1)

private theorem ports_poly : ComputableInPolyTime (fun p : List Requirement × List Nat => ports p.1 p.2) A Es :=
  mapWithInput (f := fun (p : List Requirement × List Nat) z => (original z,bridge p.1)) (snd Keys Ns)
    ((SharedDemand.original_poly.comp (snd A N)).prod (bridge_poly.comp (fst A N).fst'))

private theorem owners_poly : ComputableInPolyTime
    (fun p : List Requirement × List Nat => p.1.filter (shares p.2)) A Keys := by
  exact filterWithInput (test := fun (p : List Requirement × List Nat) r => shares p.2 r) (fst Keys Ns)
    (shares_poly.comp ((fst A R).snd'.prod (snd A R)))

theorem participantCount_poly : ComputableInPolyTime
    (fun p : List Requirement × List Nat => participantCount p.1 p.2) A encUnary :=
  (length_list R).comp owners_poly

theorem arrows_poly : ComputableInPolyTime (fun p : List Requirement × List Nat => arrows p.1 p.2) A Es := by
  let keys := (fst A R).fst'
  have first := bridge_poly.comp keys
  have second := SharedDemand.flag_poly.comp (keys.prod (snd A R))
  exact mapWithInput (f := fun (p : List Requirement × List Nat) r => (bridge p.1,flag p.1 r))
    owners_poly (first.prod second)

private theorem direct_poly : ComputableInPolyTime (fun p : (List Requirement × List Nat) × Requirement =>
    direct p.1.1 p.1.2 p.2) AR Es := by
  let input := fst A R
  let owner := snd A R
  have same := shares_poly.comp (input.snd'.prod owner)
  have normal := SharedDemand.forceEdges_poly.comp (input.fst'.prod owner)
  let ctx := fst AR N
  let z := snd AR N
  have filtered := filterWithInput (test := fun (p : (List Requirement × List Nat) × Requirement) z =>
    !p.1.2.contains z) owner.snd' (bool_not.comp (contains ctx.fst'.snd' z))
  have name := SharedDemand.flag_poly.comp (ctx.fst'.fst'.prod ctx.snd')
  have replaced := mapWithInput (f := fun (p : (List Requirement × List Nat) × Requirement) z =>
    (original z,flag p.1.1 p.2)) filtered ((SharedDemand.original_poly.comp z).prod name)
  exact same.ite replaced normal

theorem coverEdges_poly : ComputableInPolyTime (fun p : List Requirement × List Nat =>
    coverEdges p.1 p.2) A Es := by
  have kept := flatMapWithInput (f := fun (p : List Requirement × List Nat) r => direct p.1 p.2 r)
    (fst Keys Ns) direct_poly
  exact listAppend' ports_poly kept

private theorem commonPorts_poly :
    ComputableInPolyTime (fun p : Requirement × Requirement => commonPorts p.1 p.2) (encPair R R) Ns := by
  let ctx := fst (encPair R R) N
  have both := filterWithInput (test := fun (p : Requirement × Requirement) x => p.2.2.contains x)
    (fst R R).snd' (contains ctx.snd'.snd' (snd (encPair R R) N))
  exact (AutarkyProfile.dedup_poly N).comp both

theorem candidates_poly : ComputableInPolyTime candidates Keys (encList Ns) := by
  let ctx := fst (encPair Keys R) R
  have inside := mapWithInput (f := fun (p : List Requirement × Requirement) s => commonPorts p.2 s)
    (fst Keys R) (commonPorts_poly.comp (ctx.snd'.prod (snd (encPair Keys R) R)))
  exact flatMapWithInput (f := fun (keys : List Requirement) r => keys.map (commonPorts r)) id' inside

theorem profitable_poly : ComputableInPolyTime (fun p : List Requirement × List Nat => profitable p.1 p.2) A B := by
  have m := (length_list N).comp (snd Keys Ns)
  have k := (length_list R).comp owners_poly
  exact unary_lt' (unary_add' m k) (unary_mul' m k)

theorem choose_poly : ComputableInPolyTime choose Keys (encOption Ns) :=
  findWithInput (test := fun keys s => profitable keys s) candidates_poly profitable_poly

private theorem implyTable_poly : ComputableInPolyTime (fun p : Nat × (Nat × Nat) =>
    implyTable p.1 p.2) (encPair N E) T := by
  let e := snd N E
  let ctx := fst (encPair N E) Ns
  let key := snd (encPair N E) Ns
  let scope := (AutarkyProfile.dedup_poly N).comp (cons' e.fst' (cons' e.snd' (const ([] : List Nat))))
  have hit := bool_or' (bool_not.comp (contains key ctx.snd'.fst')) (contains key ctx.snd'.snd')
  exact CoverEliminate.tableOf_poly 2 scope (hit.ite (const 0) (binary_add' ctx.fst' (const 1)))

attribute [local irreducible] coverEdges arrows implyTable

theorem withIntersection_poly (cap : Nat) : ComputableInPolyTime
    (fun p : (WeightedQuery × Plan) × List Nat => withIntersection cap p.1.1 p.1.2 p.2) Job Net := by
  let q := (fst Job Keys).fst'.fst'
  let p := (fst Job Keys).fst'.snd'
  let payload := (snd Job Keys).prod (fst Job Keys).snd'
  let branch := fst Prepared F
  let f := snd Prepared F
  let g := q.fst'.fst'
  let cut := p.fst'.fst'
  have live := SharedDemand.wire_poly.comp (((g.comp branch).prod (cut.comp branch)).prod
    (((snd Job Keys).comp branch).prod f))
  have parts := mapWithInput (f := fun (p : ((WeightedQuery × Plan) × List Nat) × List Requirement) (f : Factor) =>
    wiredTable cap (wire p.1.1.1.1.1 p.1.1.2.1.1 p.2 f) f.2) p.snd'
    ((SharedDemand.wiredTable_poly cap).comp (live.prod f.snd'))
  have tag : ComputableInPolyTime taggedEdge E E :=
    (SharedDemand.original_poly.comp (fst N N)).prod (SharedDemand.original_poly.comp (snd N N))
  have links := listAppend' ((map tag).comp p.fst'.snd') (coverEdges_poly.comp payload)
  let eCtx := fst Prepared E
  let e := snd Prepared E
  have hard := mapWithInput (f := fun (p : ((WeightedQuery × Plan) × List Nat) × List Requirement) e =>
    CoverEliminate.edgeTable p.1.1.1.2 e) links (SharedDemand.edgeTable_poly.comp ((q.snd'.comp eCtx).prod e))
  have incoming := mapWithInput (f := fun (p : ((WeightedQuery × Plan) × List Nat) × List Requirement) e =>
    implyTable p.1.1.1.2 e) (arrows_poly.comp payload) (implyTable_poly.comp ((q.snd'.comp eCtx).prod e))
  let nCtx := fst Prepared N
  have costs := mapWithInput (f := fun (p : ((WeightedQuery × Plan) × List Nat) × List Requirement) x =>
    cutTable p.1.1.1.1.2 x) cut (SharedDemand.cutTable_poly.comp ((q.fst'.snd'.comp nCtx).prod (snd Prepared N)))
  have keys := SharedDemand.requirements_poly.comp (((fst WP Ns).fst'.fst'.fst').prod (fst WP Ns).snd')
  exact ((listAppend' (listAppend' (listAppend' costs parts) hard) incoming).comp
    (id'.prod keys)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] withIntersection SharedDemand.costTables choose CoverEliminate.decideWithin

theorem decidePlan_poly (cap width : Nat) : ComputableInPolyTime
    (fun p : WeightedQuery × Plan => decidePlan cap width p.1 p.2) WP (encOption B) := by
  let q := fst W P
  let p := snd W P
  have keys := SharedDemand.requirements_poly.comp (q.fst'.fst'.prod p)
  have search := choose_poly.comp keys
  let ctx := fst WP Ns
  have plain := (CoverEliminate.decideWithin_poly width).comp (q.snd'.prod (SharedDemand.costTables_poly cap))
  have rewrite := (CoverEliminate.decideWithin_poly width).comp
    (ctx.fst'.snd'.prod (withIntersection_poly cap))
  let J := encPair WP Ns
  have keep : ComputableInPolyTime (fun z : ((WeightedQuery × Plan) × List Nat) × Bool => some z.2)
      (encPair J B) (encOption B) := (optionSome B).comp (snd J B)
  have preferred := optionElimWithInput (body := fun (_ : (WeightedQuery × Plan) × List Nat) b => some b)
    rewrite (plain.comp ctx) keep
  have selected := optionElimWithInput (body := fun (p : WeightedQuery × Plan) s =>
    (CoverEliminate.decideWithin width p.1.2 (withIntersection cap p.1 p.2 s)).orElse fun _ =>
      CoverEliminate.decideWithin width p.1.2 (SharedDemand.costTables cap p.1 p.2))
    search plain (preferred.of_enc_eq (fun z => by
      simp only [Function.comp_apply]
      cases CoverEliminate.decideWithin width z.1.1.2 (withIntersection cap z.1.1 z.1.2 z.2) <;> rfl))
  exact selected

attribute [local irreducible] decidePlan SharedDemand.build

theorem run_poly (cap width : Nat) : ComputableInPolyTime (run cap width) W (encOption B) :=
  optionElimWithInput (body := fun (q : WeightedQuery) p => decidePlan cap width q p)
    (SharedDemand.build_poly cap) (const none) (decidePlan_poly cap width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection
