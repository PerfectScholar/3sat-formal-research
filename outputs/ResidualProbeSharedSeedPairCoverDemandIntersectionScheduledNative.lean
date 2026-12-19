import ResidualProbeSharedSeedPairCoverDemandIntersectionScheduled
import ResidualProbeSharedSeedPairCoverDemandIntersectionScreenNative
import ResidualProbeSharedSeedPairCoverEliminateOrderNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection.Scheduled

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open CoverSeparator (Plan)
open CoverEliminate.Scope (Scopes)
open TwinQuotient (WeightedQuery)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Es := encList (encPair N N)
private abbrev S := encList Ns
private abbrev R := encPair B Ns
private abbrev Keys := encList R
private abbrev F := encPair Ns (encPair (encList (encPair Ns N)) N)
private abbrev P := encPair (encPair Ns Es) (encList F)
private abbrev W := encPair (encPair Es Es) N
private abbrev Net := encList (encPair Ns (encList (encPair Ns N)))
private abbrev Shape := encPair (encPair S Es) Keys
private abbrev GP := encPair Es P
private abbrev Request := encPair N GP
private abbrev Prepared := encPair N Shape
private abbrev Saved := encPair (encOption Ns) Ns
private abbrev O := encOption Saved
private abbrev Try := encPair Prepared Ns
private abbrev WP := encPair W P

set_option maxHeartbeats 1450000

private theorem eligible_poly : ComputableInPolyTime (fun p : List Requirement × List Nat => eligible p.1 p.2)
    (encPair Keys Ns) B := by
  have m := (length_list N).comp (snd Keys Ns)
  have k := Intersection.participantCount_poly
  have both := bool_and' (unary_le' (const 2) m) (unary_le' (const 2) k)
  exact both.of_enc_eq (fun p => by
    apply congrArg encBool
    apply Bool.eq_iff_iff.mpr
    simp [eligible,Bool.and_eq_true])

private abbrev Input := Nat × ((Scopes × Edges) × List Requirement)

private theorem offer_poly : ComputableInPolyTime (fun p : Input × List Nat =>
    offer p.1.1 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2) Try O := by
  let ctx := fst Prepared Ns
  let s := snd Prepared Ns
  have test := eligible_poly.comp (ctx.snd'.snd'.prod s)
  have shapes := Screen.intersectionFrom_poly.comp (ctx.snd'.prod s)
  have plan := Order.schedule_poly.comp (ctx.fst'.prod shapes)
  have packed := ((optionSome Ns).comp (fst Try Ns).snd').prod (snd Try Ns)
  have link := optionMapWithInput (f := fun (p : Input × List Nat) pivots => (some p.2,pivots)) plan packed
  exact test.ite link (const none)

private def tryNext (p : Input) (seen : Option Selection) (s : List Nat) : Option Selection :=
  seen.orElse (fun _ => offer p.1 p.2.1.1 p.2.1.2 p.2.2 s)

private theorem next_poly : ComputableInPolyTime
    (fun a : (Input × Option Selection) × List Nat => tryNext a.1.1 a.1.2 a.2)
    (encPair (encPair Prepared O) Ns) O := by
  let C := encPair Prepared O
  let before := fst C Ns
  have candidate := offer_poly.comp (before.fst'.prod (snd C Ns))
  have saved := (optionSome Saved).comp (snd (encPair C Ns) Saved)
  exact (optionElimWithInput (body := fun (_ : (Input × Option Selection) × List Nat) c => some c)
    before.snd' candidate saved).of_enc_eq (fun a => by cases a.1.2 <;> rfl)

private theorem fold_first (p : Input) (xs : List (List Nat)) (seen : Option Selection) :
    xs.foldl (tryNext p) seen =
      seen.orElse (fun _ => xs.findSome? (offer p.1 p.2.1.1 p.2.1.2 p.2.2)) := by
  induction xs generalizing seen with
  | nil => cases seen <;> rfl
  | cons s tail ih =>
    rw [List.foldl_cons,ih]
    cases seen with
    | some c => simp [tryNext]
    | none =>
      cases found : offer p.1 p.2.1.1 p.2.1.2 p.2.2 s <;>
        simp [tryNext,found]

private theorem first_poly : ComputableInPolyTime
    (fun p : Input => (candidates p.2.2).findSome? (offer p.1 p.2.1.1 p.2.1.2 p.2.2)) Prepared O := by
  have choices := Intersection.candidates_poly.comp (snd N Shape).snd'
  have all := mapWithInput (f := fun (p : Input) s => offer p.1 p.2.1.1 p.2.1.2 p.2.2 s)
    choices offer_poly
  have run := foldlWith_of_bounded_growth (step := tryNext)
    (id' (encIn := Prepared)) choices (const (encOut := O) none) next_poly all.polyBounded_length (fun p seen s has => by
      cases seen with
      | none =>
        have item := List.mem_map_of_mem (f := offer p.1 p.2.1.1 p.2.1.2 p.2.2) has
        have small := length_le_encList_of_mem O item
        exact small.trans (Nat.le_add_left ..)
      | some c => simp [tryNext])
  exact run.of_enc_eq (fun p => by rw [fold_first]; rfl)

attribute [local irreducible] Order.schedule requirements Screen.componentScopes

theorem choose_poly : ComputableInPolyTime
    (fun p : Nat × (Edges × Plan) => choose p.1 p.2.1 p.2.2) Request O := by
  have prepared := (fst N GP).prod (Screen.commonShape_poly.comp (snd N GP))
  exact (first_poly.comp prepared).of_enc_eq (fun _ => rfl)

theorem selection_poly : ComputableInPolyTime
    (fun p : Nat × (Edges × Plan) => selection p.1 p.2.1 p.2.2) Request O := by
  have base := Order.schedule_poly.comp ((fst N GP).prod (Screen.plainScopes_poly.comp (snd N GP)))
  have packed := (const (encOut := encOption Ns) none).prod (snd Request Ns)
  have fallback := optionMapWithInput (f := fun (_ : Nat × (Edges × Plan)) order => (none,order)) base packed
  have result := optionElimWithInput (body := fun (_ : Nat × (Edges × Plan)) c => some c) choose_poly fallback
    ((optionSome Saved).comp (snd Request Saved))
  exact result.of_enc_eq (fun p => by cases h : choose p.1 p.2.1 p.2.2 <;> simp [selection,h,Function.comp_apply])

private theorem tables_poly (cap : Nat) :
    ComputableInPolyTime (fun a : (WeightedQuery × Plan) × Option (List Nat) => tables cap a.1.1 a.1.2 a.2)
      (encPair WP (encOption Ns)) Net := by
  let data := encPair WP (encOption Ns)
  let q := fst data Ns
  let which := snd WP (encOption Ns)
  have plain := (SharedDemand.costTables_poly cap).comp (fst WP (encOption Ns))
  have intersected := (Intersection.withIntersection_poly cap).comp (q.fst'.prod (snd data Ns))
  exact (optionElimWithInput (body := fun (a : (WeightedQuery × Plan) × Option (List Nat)) s =>
    withIntersection cap a.1.1 a.1.2 s) which plain intersected).of_enc_eq (fun a => by cases a.2 <;> rfl)

theorem tablesTime (cap : Nat) :
    ComputableInPolyTime (fun a : (WeightedQuery × Plan) × Option (List Nat) => tables cap a.1.1 a.1.2 a.2)
      (encPair WP (encOption Ns)) Net := tables_poly cap

attribute [local irreducible] tables selection Order.answer

theorem decidePlan_poly (cap width : Nat) : ComputableInPolyTime
    (fun p : WeightedQuery × Plan => decidePlan cap width p.1 p.2) WP (encOption B) := by
  let q := fst W P
  let p := snd W P
  have choice := selection_poly.comp ((const width).prod (q.fst'.fst'.prod p))
  let ctx := fst WP Saved
  let picked := snd WP Saved
  have build := (tables_poly cap).comp (ctx.prod picked.fst')
  have evaluate : ComputableInPolyTime (fun p : (WeightedQuery × Plan) × Selection =>
      Order.answer p.1.1.2 width p.2.2 (tables cap p.1.1 p.1.2 p.2.1))
      (encPair WP Saved) (encOption B) :=
    ((Order.answer_poly width).comp ((ctx.fst'.snd'.prod build).prod picked.snd')).of_enc_eq (fun _ => rfl)
  have run := optionElimWithInput (body := fun (p : WeightedQuery × Plan) (c : Selection) =>
    Order.answer p.1.2 width c.2 (tables cap p.1 p.2 c.1)) choice (const none) evaluate
  exact run.of_enc_eq (fun p => by cases h : selection width p.1.1.1 p.2 <;> simp [decidePlan,h,Function.comp_apply])

attribute [local irreducible] decidePlan SharedDemand.build

theorem run_poly (cap width : Nat) : ComputableInPolyTime (run cap width) W (encOption B) :=
  optionElimWithInput (body := fun (q : WeightedQuery) p => decidePlan cap width q p)
    (SharedDemand.build_poly cap) (const none) (decidePlan_poly cap width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection.Scheduled
