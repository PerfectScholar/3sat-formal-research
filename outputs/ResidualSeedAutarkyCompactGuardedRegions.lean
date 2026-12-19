import ResidualSeedAutarkyCompactBitPivotRegions
import ResidualSeedAutarkyCompactGuardedPortTable

namespace CanonicalResidual.SeedAutarky.Compact.GuardedRegions

open Cslib.Logic.PL
open ConditionalHornPairs.Regional (Names Parts)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open Paired.RegionalProjection (Zone SlicesExact projectedPhases phases_exact)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardedCoreProjection (Projects)
open TwoTerminal (localRows)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

abbrev Menu := (Names × Names) × (List (CNF Nat) × List (CNF Nat))
abbrev Base := CNF Nat × Oracle

def collectAll {α : Type} (reports : List (Option α)) : Option (List α) :=
  if reports.all Option.isSome then some (reports.filterMap id) else none

theorem collected {α : Type} {reports : List (Option α)} {items : List α}
    (hit : collectAll reports = some items) :
    (∀ report ∈ reports,report.isSome = true) ∧ ∀ item, item ∈ items ↔ some item ∈ reports := by
  unfold collectAll at hit
  split at hit
  · rename_i good
    cases hit
    exact ⟨List.all_eq_true.mp good,fun item => by simp [List.mem_filterMap]⟩
  · contradiction

def cacheAt (p : Parts) (b : Names) : Option Menu :=
  let ports := boundary p.1.distinctVars b
  (BitPivot.localPlan p b).map fun bs => ((b,ports),(bs,projectedPhases bs ports))

def cache (p : Parts) : Option (List Menu) :=
  collectAll ((sourceRegions p.2).map (cacheAt p))

theorem cache_entry {p : Parts} {ms : List Menu} (hit : cache p = some ms) (m : Menu) :
    m ∈ ms ↔ ∃ b ∈ sourceRegions p.2,cacheAt p b = some m := by
  have found := (collected hit).2 m
  simpa [List.mem_map,eq_comm] using found

theorem cache_covers {p : Parts} {ms : List Menu} (hit : cache p = some ms)
    {b : Names} (here : b ∈ sourceRegions p.2) : ∃ m ∈ ms,cacheAt p b = some m := by
  have present : cacheAt p b ∈ (sourceRegions p.2).map (cacheAt p) := List.mem_map_of_mem here
  have ok := (collected hit).1 _ present
  cases h : cacheAt p b with
  | none => simp [h] at ok
  | some m => exact ⟨m,(cache_entry hit m).mpr ⟨b,here,h⟩,rfl⟩

theorem cacheAt_shape {p : Parts} {b : Names} {m : Menu} (hit : cacheAt p b = some m) :
    ∃ bs,BitPivot.localPlan p b = some bs ∧ m = ((b,boundary p.1.distinctVars b),(bs,
      projectedPhases bs (boundary p.1.distinctVars b))) := by
  obtain ⟨bs,cut,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨bs,cut,rfl⟩

def consequences (base : Base) (pin : Literal Nat) : Clause Nat :=
  (GuardImplicationTable.vertices base.1).filter (GuardImplicationTable.precedes base.2 pin)

theorem consequences_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    (pin : Literal Nat) {a : Nat → Bool} (model : f.eval a = true) (pinTrue : pin.eval a = true) :
    GuardAnchorChain.Fits (consequences (f,GuardImplicationTable.build f) pin) a := by
  intro l hl
  exact (GuardImplicationTable.precedes_exact width pin l).mp (List.mem_filter.mp hl).2 a model pinTrue

def restricted (pins : Clause Nat) (ports : Names) (fs : List (CNF Nat)) : List (CNF Nat) :=
  let guard := pins.filter fun l => ports.contains l.1
  fs.map fun f => GuardAnchorChain.condition (f,guard)

def summarize (pins : Clause Nat) (m : Menu) : Option (CNF Nat) :=
  if (PortTable.free pins m.1.2).length ≤ 2 then some (PortTable.build pins m.1.2 m.2.1)
  else JointPhaseHull.checked (restricted pins m.1.2 m.2.2)

def zone (pins : Clause Nat) (m : Menu) : Option Zone :=
  (summarize pins m).map fun h => (m.1.1,(h,m.2.1))

private theorem summary_facts {f h : CNF Nat} {b ports : Names} {pins : Clause Nat} {bs : List (CNF Nat)}
    (law : SlicesExact f bs)
    (got : summarize pins ((b,ports),(bs,projectedPhases bs ports)) = some h) :
    (∀ r ∈ h,r.length ≤ 2) ∧ ∀ a : Nat → Bool,GuardAnchorChain.Fits pins a →
      (h.eval a = true ↔ Projects f ports a) := by
  unfold summarize at got
  split at got
  · rename_i small
    cases got
    have width (s : CNF Nat) (hs : s ∈ bs) :=
      (CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ClauseMinimum.narrow_exact s).mp (law.1 s hs)
    refine ⟨PortTable.build_width small,fun a fits => (PortTable.build_exact width small a fits).trans ?_⟩
    constructor
    · rintro ⟨s,hs,w,model,agree⟩
      exact ⟨w,(law.2 w).mpr ⟨s,hs,model⟩,agree⟩
    · rintro ⟨w,model,agree⟩
      obtain ⟨s,hs,yes⟩ := (law.2 w).mp model
      exact ⟨s,hs,w,yes,agree⟩
  · refine ⟨fun r hr => JointPhaseHull.hull_binary r ((JointPhaseHull.checked_sublist got).subset hr),?_⟩
    intro a fits
    apply (JointPhaseHull.checked_exact got a).trans
    apply Iff.trans _ (phases_exact law a)
    simp only [restricted,List.mem_map,exists_exists_and_eq_and]
    constructor
    · rintro ⟨s,hs,model⟩
      exact ⟨s,hs,((GuardAnchorChain.condition_exact ..).mp model).2⟩
    · rintro ⟨s,hs,model⟩
      exact ⟨s,hs,(GuardAnchorChain.condition_exact ..).mpr ⟨fun l hl => fits l (List.mem_filter.mp hl).1,model⟩⟩

theorem zone_facts {p : Parts} {b : Names} {pinset : Clause Nat} {m : Menu} {z : Zone}
    (menu : cacheAt p b = some m) (hit : zone pinset m = some z) :
    z.1 = b ∧
    (∀ r ∈ z.2.1,r.length ≤ 2) ∧ (∀ s ∈ z.2.2,∀ r ∈ s,r.length ≤ 2) ∧
    (∀ a : Nat → Bool,(localRows p.2 b).eval a = true ↔ ∃ s ∈ z.2.2,s.eval a = true) ∧
    ∀ a : Nat → Bool,GuardAnchorChain.Fits pinset a →
      (z.2.1.eval a = true ↔ Projects (localRows p.2 b) (boundary p.1.distinctVars b) a) := by
  obtain ⟨bs,cover,rfl⟩ := cacheAt_shape menu
  obtain ⟨h,hull,rfl⟩ := Option.map_eq_some_iff.mp hit
  have law := BitPivot.plan_exact cover
  obtain ⟨width,exactly⟩ := summary_facts law hull
  exact ⟨rfl,width,fun s hs => (CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ClauseMinimum.narrow_exact s).mp
    (law.1 s hs),law.2,exactly⟩

theorem impossible_pin {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (l : Literal Nat)
    (dead : GuardImplicationTable.precedes (GuardImplicationTable.build f) l l.negate = true)
    {a : Nat → Bool} (model : f.eval a = true) (lit : l.eval a = true) : False := by
  have both := (GuardImplicationTable.precedes_exact width l l.negate).mp dead a model lit
  rcases l with ⟨v,b⟩
  cases b <;> cases h : a v <;> simp_all [Literal.eval,Std.Sat.Literal.negate]

#print axioms collected
#print axioms cache_entry
#print axioms cache_covers
#print axioms consequences_exact
#print axioms zone_facts
#print axioms impossible_pin

end CanonicalResidual.SeedAutarky.Compact.GuardedRegions
