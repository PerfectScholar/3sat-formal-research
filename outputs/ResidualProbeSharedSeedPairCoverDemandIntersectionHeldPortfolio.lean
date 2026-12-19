import ResidualProbeSharedSeedPairCoverDemandIntersectionBlockPortfolio
import ResidualProbeSharedSeedPairCoverEliminateHeldOrderNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection.Scheduled.HeldPortfolio

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open CoverSeparator (Plan Checked)
open TwinQuotient (WeightedQuery weightedWithin)

def heldPlain (width : Nat) (g : Edges) (p : Plan) : Option Selection :=
  (Order.Held.schedule width (Screen.plainScopes g p)).map (fun order => (none,order))

def selection (width : Nat) (g : Edges) (p : Plan) : Option Selection :=
  (BlockPortfolio.selection width g p).orElse (fun _ => heldPlain width g p)

theorem selection_valid {width : Nat} {g : Edges} {p : Plan} {c : Selection}
    (found : selection width g p = some c) :
    Order.Blocks.Schedules width (selectedScopes g p c.1) c.2 := by
  cases prior : BlockPortfolio.selection width g p with
  | some old =>
    have same : old = c := by simpa [selection,prior] using found
    exact BlockPortfolio.selection_valid (same ▸ prior)
  | none =>
    cases plan : Order.Held.schedule width (Screen.plainScopes g p) with
    | none => simp [selection,prior,heldPlain,plan] at found
    | some order =>
      have same : ((none : Option (List Nat)),order) = c := by
        simpa [selection,prior,heldPlain,plan] using found
      subst c
      exact Order.Held.schedule_valid plan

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
    have out : Order.answer q.2 width c.2 (tables cap q p c.1) = some b := by
      simpa only [decidePlan,picked] using found
    exact (Order.answer_exact out).trans ((tables_budget cap q p c.1).trans
      ((tables_exact plan).trans (plan_exact plan)))

theorem preserves_block {cap width regionWidth : Nat} {q : WeightedQuery} {p : Plan} {b : Bool}
    (plan : Checked q (vertices q.1.1) regionWidth cap p)
    (old : BlockPortfolio.decidePlan cap width q p = some b) : decidePlan cap width q p = some b := by
  cases before : BlockPortfolio.selection width q.1.1 p with
  | some c =>
    simpa [decidePlan,selection,before] using
      (show Order.answer q.2 width c.2 (tables cap q p c.1) = some b by
        simpa only [BlockPortfolio.decidePlan,before] using old)
  | none =>
    cases new : heldPlain width q.1.1 p with
    | none => simpa [decidePlan,selection,before,new] using
        (show Scheduled.decidePlan cap width q p = some b by
          simpa only [BlockPortfolio.decidePlan,before] using old)
    | some c =>
      have pick : selection width q.1.1 p = some c := by simp [selection,before,new]
      obtain ⟨b',built⟩ := (selection_valid pick).answer (limit := q.2) (tables_scope cap q p c.1)
      have out : decidePlan cap width q p = some b' := by simpa only [decidePlan,pick] using built
      have same := Bool.eq_iff_iff.mpr ((decidePlan_exact plan out).trans
        (BlockPortfolio.decidePlan_exact plan old).symm)
      rwa [same] at out

def run (cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (SharedDemand.build cap q).elim none (decidePlan cap width q)

theorem run_exact {cap width : Nat} {q : WeightedQuery} {b : Bool} (out : run cap width q = some b) :
    b = true ↔ weightedWithin q := by
  cases built : SharedDemand.build cap q with
  | none => simp [run,built] at out
  | some p =>
    exact decidePlan_exact (SharedDemand.build_checked built) (by simpa only [run,built,Option.elim_some] using out)

theorem run_preserves_block {cap width : Nat} {q : WeightedQuery} {b : Bool}
    (old : BlockPortfolio.run cap width q = some b) : run cap width q = some b := by
  cases built : SharedDemand.build cap q with
  | none => simp [BlockPortfolio.run,built] at old
  | some p =>
    simpa only [run,built,Option.elim_some] using preserves_block (SharedDemand.build_checked built)
      (by simpa only [BlockPortfolio.run,built,Option.elim_some] using old)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Es := encList (encPair N N)
private abbrev P := encPair (encPair Ns Es) (encList (encPair Ns (encPair (encList (encPair Ns N)) N)))
private abbrev W := encPair (encPair Es Es) N
private abbrev Saved := encPair (encOption Ns) Ns
private abbrev O := encOption Saved
private abbrev GP := encPair Es P
private abbrev Request := encPair N GP
private abbrev WP := encPair W P

set_option maxHeartbeats 1600000

private theorem heldPlain_poly :
    ComputableInPolyTime (fun p : Nat × (Edges × Plan) => heldPlain p.1 p.2.1 p.2.2) Request O := by
  have planned := Order.Held.schedule_poly.comp ((fst N GP).prod (Screen.plainScopes_poly.comp (snd N GP)))
  exact (optionMapWithInput (f := fun (_ : Nat × (Edges × Plan)) order => (none,order))
    planned ((const (encOut := encOption Ns) none).prod (snd Request Ns))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] heldPlain BlockPortfolio.selection

theorem selection_poly :
    ComputableInPolyTime (fun p : Nat × (Edges × Plan) => selection p.1 p.2.1 p.2.2) Request O := by
  have next := optionElimWithInput (body := fun (_ : Nat × (Edges × Plan)) c => some c)
    BlockPortfolio.selection_poly heldPlain_poly ((optionSome Saved).comp (snd Request Saved))
  exact next.of_enc_eq (fun p => by
    cases found : BlockPortfolio.selection p.1 p.2.1 p.2.2 <;> simp [selection,found])

attribute [local irreducible] tables selection Order.answer Scheduled.decidePlan

theorem decidePlan_poly (cap width : Nat) :
    ComputableInPolyTime (fun p : WeightedQuery × Plan => decidePlan cap width p.1 p.2) WP (encOption B) := by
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

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection.Scheduled.HeldPortfolio
