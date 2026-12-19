import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative
import ResidualProbeSharedSeedPairCoverDemandIntersectionScheduledNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection.Scheduled.BlockPortfolio

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open CoverSeparator (Plan Checked)
open CoverEliminate (Network)
open CoverEliminate.Scope (Scopes)
open CoverEliminate.Order.Blocks (Schedules blockSchedule blockSchedule_valid blockSchedule_poly)
open TwinQuotient (WeightedQuery weightedWithin)

def offer (width : Nat) (fixed : Scopes) (retained : Edges) (keys : List Requirement) (s : List Nat) :
    Option Selection :=
  if eligible keys s then
    (blockSchedule width (Screen.intersectionFrom fixed retained keys s)).map (fun order => (some s,order))
  else none

def choose (width : Nat) (g : Edges) (p : Plan) : Option Selection :=
  let keys := requirements g p
  let setup := Screen.cutScopes p ++ Screen.componentScopes g p
  let retained := p.1.2.map taggedEdge
  (candidates keys).findSome? (offer width setup retained keys)

def selection (width : Nat) (g : Edges) (p : Plan) : Option Selection :=
  (choose width g p).orElse fun _ =>
    (blockSchedule width (Screen.plainScopes g p)).map (fun order => (none,order))

theorem selection_valid {width : Nat} {g : Edges} {p : Plan} {c : Selection}
    (found : selection width g p = some c) :
    Schedules width (selectedScopes g p c.1) c.2 := by
  cases h : choose width g p with
  | none =>
    cases order : blockSchedule width (Screen.plainScopes g p) with
    | none => simp [selection,h,order] at found
    | some pivots =>
      have same : ((none : Option (List Nat)),pivots) = c := by simpa [selection,h,order] using found
      subst c
      exact blockSchedule_valid order
  | some r =>
    have same : r = c := by simpa [selection,h] using found
    subst c
    obtain ⟨s,_,hit⟩ := List.exists_of_findSome?_eq_some h
    change (if eligible (requirements g p) s then
      (blockSchedule width (Screen.intersectionScopes g p s)).map (fun order => (some s,order))
      else none) = some r at hit
    split at hit
    · cases done : blockSchedule width (Screen.intersectionScopes g p s) with
      | none => simp [done] at hit
      | some pivots =>
        have eq : (some s,pivots) = r := by simpa only [done,Option.map_some,Option.some.injEq] using hit
        subst r
        exact blockSchedule_valid done
    · contradiction

def decidePlan (cap width : Nat) (q : WeightedQuery) (p : Plan) : Option Bool :=
  match selection width q.1.1 p with
  | none => Scheduled.decidePlan cap width q p
  | some c => Order.answer q.2 width c.2 (tables cap q p c.1)

theorem decidePlan_exact {cap width regionWidth : Nat} {q : WeightedQuery} {p : Plan} {b : Bool}
    (plan : Checked q (vertices q.1.1) regionWidth cap p)
    (found : decidePlan cap width q p = some b) : b = true ↔ weightedWithin q := by
  cases picked : selection width q.1.1 p with
  | none => exact Scheduled.decidePlan_exact plan (by simpa only [decidePlan,picked] using found)
  | some c =>
    have out : Order.answer q.2 width c.2 (tables cap q p c.1) = some b :=
      by simpa only [decidePlan,picked] using found
    exact (Order.answer_exact out).trans ((tables_budget cap q p c.1).trans
      ((tables_exact plan).trans (plan_exact plan)))

theorem preserves_scheduled {cap width regionWidth : Nat} {q : WeightedQuery} {p : Plan} {b : Bool}
    (plan : Checked q (vertices q.1.1) regionWidth cap p)
    (old : Scheduled.decidePlan cap width q p = some b) : decidePlan cap width q p = some b := by
  cases choice : selection width q.1.1 p with
  | none => simpa [decidePlan,choice] using old
  | some c =>
    obtain ⟨b',answer⟩ := (selection_valid choice).answer (limit := q.2) (tables_scope cap q p c.1)
    have out : decidePlan cap width q p = some b' := by simpa only [decidePlan,choice] using answer
    have same := Bool.eq_iff_iff.mpr ((decidePlan_exact plan out).trans (Scheduled.decidePlan_exact plan old).symm)
    rwa [same] at out

def run (cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (SharedDemand.build cap q).elim none (decidePlan cap width q)

theorem run_exact {cap width : Nat} {q : WeightedQuery} {b : Bool} (h : run cap width q = some b) :
    b = true ↔ weightedWithin q := by
  cases built : SharedDemand.build cap q with
  | none => simp [run,built] at h
  | some p =>
    exact decidePlan_exact (SharedDemand.build_checked built)
      (by simpa only [run,built,Option.elim_some] using h)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Es := encList (encPair N N)
private abbrev S := encList Ns
private abbrev Keys := encList (encPair B Ns)
private abbrev P := encPair (encPair Ns Es) (encList (encPair Ns (encPair (encList (encPair Ns N)) N)))
private abbrev W := encPair (encPair Es Es) N
private abbrev Saved := encPair (encOption Ns) Ns
private abbrev O := encOption Saved
private abbrev GP := encPair Es P
private abbrev Shape := encPair (encPair S Es) Keys
private abbrev Input := Nat × ((Scopes × Edges) × List Requirement)
private abbrev Prepared := encPair N Shape
private abbrev Request := encPair N GP
private abbrev WP := encPair W P

set_option maxHeartbeats 1600000

private theorem offer_poly :
    ComputableInPolyTime (fun p : Input × List Nat => offer p.1.1 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2)
      (encPair Prepared Ns) O := by
  let input := encPair Prepared Ns
  let ctx := fst Prepared Ns
  let s := snd Prepared Ns
  let query := ctx.snd'.snd'.prod s
  have m := (length_list N).comp s
  have k := Intersection.participantCount_poly.comp query
  have valid := bool_and' (unary_le' (const 2) m) (unary_le' (const 2) k)
  have newScopes := Screen.intersectionFrom_poly.comp (ctx.snd'.prod s)
  have planned := blockSchedule_poly.comp (ctx.fst'.prod newScopes)
  have packet := ((optionSome Ns).comp (fst input Ns).snd').prod (snd input Ns)
  have out := optionMapWithInput (f := fun (p : Input × List Nat) order => (some p.2,order)) planned packet
  exact (valid.ite out (const none)).of_enc_eq (fun p => by
    simp [offer,eligible,Function.comp_apply])

attribute [local irreducible] offer blockSchedule

theorem choose_poly : ComputableInPolyTime (fun p : Nat × (Edges × Plan) => choose p.1 p.2.1 p.2.2) Request O := by
  have prepared := (fst N GP).prod (Screen.commonShape_poly.comp (snd N GP))
  have tries := Intersection.candidates_poly.comp (snd N Shape).snd'
  have scan := Order.Blocks.findSome_poly (offer := fun (p : Input) s =>
    offer p.1 p.2.1.1 p.2.1.2 p.2.2 s) tries offer_poly
  exact (scan.comp prepared).of_enc_eq (fun _ => rfl)

attribute [local irreducible] choose

theorem selection_poly : ComputableInPolyTime
    (fun p : Nat × (Edges × Plan) => selection p.1 p.2.1 p.2.2) Request O := by
  have base := blockSchedule_poly.comp ((fst N GP).prod (Screen.plainScopes_poly.comp (snd N GP)))
  have packed := (const (encOut := encOption Ns) none).prod (snd Request Ns)
  have fallback := optionMapWithInput (f := fun (_ : Nat × (Edges × Plan)) order => (none,order)) base packed
  have result := optionElimWithInput (body := fun (_ : Nat × (Edges × Plan)) c => some c) choose_poly fallback
    ((optionSome Saved).comp (snd Request Saved))
  exact result.of_enc_eq (fun p => by cases h : choose p.1 p.2.1 p.2.2 <;> simp [selection,h,Function.comp_apply])

attribute [local irreducible] tables selection Order.answer Scheduled.decidePlan

theorem decidePlan_poly (cap width : Nat) : ComputableInPolyTime
    (fun p : WeightedQuery × Plan => decidePlan cap width p.1 p.2) WP (encOption B) := by
  let q := fst W P
  let p := snd W P
  have choice := selection_poly.comp ((const width).prod (q.fst'.fst'.prod p))
  let ctx := fst WP Saved
  let picked := snd WP Saved
  have build := (Scheduled.tablesTime cap).comp (ctx.prod picked.fst')
  have evaluate : ComputableInPolyTime (fun p : (WeightedQuery × Plan) × Selection =>
      Order.answer p.1.1.2 width p.2.2 (tables cap p.1.1 p.1.2 p.2.1))
      (encPair WP Saved) (encOption B) :=
    ((Order.answer_poly width).comp ((ctx.fst'.snd'.prod build).prod picked.snd')).of_enc_eq (fun _ => rfl)
  have run := optionElimWithInput (body := fun (p : WeightedQuery × Plan) (c : Selection) =>
    Order.answer p.1.2 width c.2 (tables cap p.1 p.2 c.1)) choice (Scheduled.decidePlan_poly cap width) evaluate
  exact run.of_enc_eq (fun p => by cases h : selection width p.1.1.1 p.2 <;> simp [decidePlan,h,Function.comp_apply])

attribute [local irreducible] decidePlan SharedDemand.build

theorem run_poly (cap width : Nat) : ComputableInPolyTime (run cap width) W (encOption B) :=
  optionElimWithInput (body := fun (q : WeightedQuery) p => decidePlan cap width q p)
    (SharedDemand.build_poly cap) (const none) (decidePlan_poly cap width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection.Scheduled.BlockPortfolio
