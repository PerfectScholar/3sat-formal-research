import ResidualProbeSharedSeedPairCoverDemandIntersectionScreen
import ResidualProbeSharedSeedPairCoverDemandIntersectionNative
import ResidualProbeSharedSeedPairCoverEliminateScopeNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection.Screen

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open CoverSeparator (Plan)
open CoverAdditive (Factor)
open CoverEliminate.Scope (Scopes ready)
open TwinQuotient (WeightedQuery)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Es := encList (encPair N N)
private abbrev E := encPair N N
private abbrev S := encList Ns
private abbrev R := encPair B Ns
private abbrev Keys := encList R
private abbrev F := encPair Ns (encPair (encList (encPair Ns N)) N)
private abbrev P := encPair (encPair Ns Es) (encList F)
private abbrev W := encPair (encPair Es Es) N
private abbrev GP := encPair Es P
private abbrev PreparedPlan := encPair GP Keys
private abbrev Shape := encPair (encPair S Es) Keys
private abbrev Request := encPair N GP
private abbrev Prepared := encPair N Shape
private abbrev WP := encPair W P

set_option maxHeartbeats 1450000

private theorem edgeScope_poly : ComputableInPolyTime (fun e : Nat × Nat => [e.1,e.2].dedup) E Ns :=
  (AutarkyProfile.dedup_poly N).comp (cons' (fst N N) (cons' (snd N N) (const ([] : List Nat))))

private theorem edgeScopes_poly : ComputableInPolyTime edgeScopes Es S := map edgeScope_poly

private theorem cutScopes_poly : ComputableInPolyTime cutScopes P S := by
  let front := (fst (encPair Ns Es) (encList F)).fst'
  have single := cons' SharedDemand.original_poly (const ([] : List Nat))
  exact ((map single).comp front).of_enc_eq (fun _ => rfl)

private theorem wireScope_poly : ComputableInPolyTime wireScope Es Ns :=
  (AutarkyProfile.dedup_poly N).comp (map (snd N N))

private theorem tagged_poly : ComputableInPolyTime taggedEdge E E :=
  (SharedDemand.original_poly.comp (fst N N)).prod (SharedDemand.original_poly.comp (snd N N))

private theorem components_poly : ComputableInPolyTime
    (fun a : (Edges × Plan) × List Requirement => a.1.2.2.map
      (fun f => wireScope (wire a.1.1 a.1.2.1.1 a.2 f))) PreparedPlan S := by
  let leaf := fst PreparedPlan F
  let f := snd PreparedPlan F
  have graph := leaf.fst'.fst'
  have cut := leaf.fst'.snd'.fst'.fst'
  have wired := SharedDemand.wire_poly.comp ((graph.prod cut).prod (leaf.snd'.prod f))
  exact mapWithInput (f := fun (a : (Edges × Plan) × List Requirement) (f : Factor) =>
    wireScope (wire a.1.1 a.1.2.1.1 a.2 f)) (fst GP Keys).snd'.snd' (wireScope_poly.comp wired)

private theorem prepared_poly : ComputableInPolyTime
    (fun a : Edges × Plan => (a,requirements a.1 a.2)) GP PreparedPlan :=
  id'.prod SharedDemand.requirements_poly

theorem plainScopes_poly : ComputableInPolyTime (fun a : Edges × Plan => plainScopes a.1 a.2) GP S := by
  let p := (fst GP Keys).snd'
  have cs := cutScopes_poly.comp p
  have retained := (map tagged_poly).comp p.fst'.snd'
  have hard := edgeScopes_poly.comp (listAppend' retained (SharedDemand.obligations_poly.comp (snd GP Keys)))
  exact ((listAppend' (listAppend' cs hard) components_poly).comp prepared_poly).of_enc_eq (fun _ => rfl)

theorem commonShape_poly : ComputableInPolyTime
    (fun a : Edges × Plan => ((cutScopes a.2 ++ componentScopes a.1 a.2,a.2.1.2.map taggedEdge),
      requirements a.1 a.2)) GP Shape := by
  let p := (fst GP Keys).snd'
  have fixed := listAppend' (cutScopes_poly.comp p) components_poly
  have retained := (map tagged_poly).comp p.fst'.snd'
  exact (((fixed.prod retained).prod (snd GP Keys)).comp prepared_poly).of_enc_eq (fun _ => rfl)

theorem intersectionFrom_poly : ComputableInPolyTime
    (fun a : ((Scopes × Edges) × List Requirement) × List Nat =>
      intersectionFrom a.1.1.1 a.1.1.2 a.1.2 a.2) (encPair Shape Ns) S := by
  let x := fst Shape Ns
  let keys := x.snd'.prod (snd Shape Ns)
  have expanded := edgeScopes_poly.comp (listAppend' x.fst'.snd' (Intersection.coverEdges_poly.comp keys))
  have implications := edgeScopes_poly.comp (Intersection.arrows_poly.comp keys)
  exact listAppend' (listAppend' x.fst'.fst' expanded) implications

attribute [local irreducible] intersectionFrom plainScopes ready requirements wire

theorem chooseReady_poly : ComputableInPolyTime
    (fun p : Nat × (Edges × Plan) => chooseReady p.1 p.2.1 p.2.2) Request (encOption Ns) := by
  have prepared := (fst N GP).prod (commonShape_poly.comp (snd N GP))
  let ctx := fst Prepared Ns
  let s := snd Prepared Ns
  have profit := Intersection.profitable_poly.comp (ctx.snd'.snd'.prod s)
  have scopes := intersectionFrom_poly.comp (ctx.snd'.prod s)
  have finishes := Scope.ready_poly.comp (ctx.fst'.prod scopes)
  have scan := findWithInput (test := fun (p : Nat × ((Scopes × Edges) × List Requirement)) s =>
    profitable p.2.2 s && ready p.1 (intersectionFrom p.2.1.1 p.2.1.2 p.2.2 s))
    (Intersection.candidates_poly.comp (snd N Shape).snd') (bool_and' profit finishes)
  exact (scan.comp prepared).of_enc_eq (fun _ => rfl)

attribute [local irreducible] chooseReady

theorem representation_poly : ComputableInPolyTime
    (fun p : Nat × (Edges × Plan) => representation p.1 p.2.1 p.2.2) Request
    (encOption (encOption Ns)) := by
  have base := Scope.ready_poly.comp ((fst N GP).prod (plainScopes_poly.comp (snd N GP)))
  have fallback := base.ite (const (encOut := encOption (encOption Ns)) (some none)) (const none)
  let s := snd Request Ns
  have packed := (optionSome (encOption Ns)).comp ((optionSome Ns).comp s)
  exact (optionElimWithInput (body := fun (_ : Nat × (Edges × Plan)) s => some (some s))
    chooseReady_poly fallback packed).of_enc_eq (fun p => by
      simp only [Function.comp_apply]
      cases found : chooseReady p.1 p.2.1 p.2.2 <;> simp [representation,found])

attribute [local irreducible] representation SharedDemand.costTables withIntersection CoverEliminate.decideWithin

theorem decidePlan_poly (cap width : Nat) : ComputableInPolyTime
    (fun p : WeightedQuery × Plan => decidePlan cap width p.1 p.2) WP (encOption B) := by
  let q := fst W P
  let p := snd W P
  have route := representation_poly.comp ((const width).prod (q.fst'.fst'.prod p))
  let choice := encOption Ns
  let branch := encPair WP choice
  let request := fst WP choice
  have plain := ((CoverEliminate.decideWithin_poly width).comp (q.snd'.prod (SharedDemand.costTables_poly cap))).comp request
  let ctx := fst branch Ns
  have values := (Intersection.withIntersection_poly cap).comp (ctx.fst'.prod (snd branch Ns))
  have joined := (CoverEliminate.decideWithin_poly width).comp (ctx.fst'.fst'.snd'.prod values)
  have answer := optionElimWithInput (body := fun (p : (WeightedQuery × Plan) × Option (List Nat)) s =>
    CoverEliminate.decideWithin width p.1.1.2 (withIntersection cap p.1.1 p.1.2 s))
    (snd WP choice) plain joined
  have all := optionElimWithInput (body := fun (p : WeightedQuery × Plan) saved =>
    saved.elim (CoverEliminate.decideWithin width p.1.2 (SharedDemand.costTables cap p.1 p.2)) (fun s =>
      CoverEliminate.decideWithin width p.1.2 (withIntersection cap p.1 p.2 s))) route (const none) answer
  exact all.of_enc_eq (fun p => by
    simp only [Function.comp_apply]
    cases h : representation width p.1.1.1 p.2 with
    | none => simp [decidePlan,h]
    | some c => cases c <;> simp [decidePlan,h])

attribute [local irreducible] decidePlan SharedDemand.build

theorem run_poly (cap width : Nat) : ComputableInPolyTime (run cap width) W (encOption B) :=
  optionElimWithInput (body := fun (q : WeightedQuery) p => decidePlan cap width q p)
    (SharedDemand.build_poly cap) (const none) (decidePlan_poly cap width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection.Screen
