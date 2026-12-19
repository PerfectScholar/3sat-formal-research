import ResidualSeedAutarkyCompactGuardedRegions

namespace CanonicalResidual.SeedAutarky.Compact.GuardedRegions

open Cslib.Logic.PL
open ConditionalHornPairs.Regional (Parts Names glue_regions)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary region_agree)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open Paired.RegionalProjection
open Paired.RegionalProjection.Release (assemble assembled_eval assembled_binary)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardedCoreProjection (Projects)
open TwoTerminal (localRows mem_local)

set_option maxRecDepth 26000
set_option maxHeartbeats 8800000

def branch (base : Base) (ms : List Menu) (pin : Literal Nat) : Option (List Prepared) :=
  if GuardImplicationTable.precedes base.2 pin pin.negate then some []
  else
    let forced := consequences base pin
    (collectAll (ms.map (zone forced))).map fun zs => [(assemble (base.1 ++ [[pin]]) zs,zs)]

def both (base : Base) (ms : List Menu) (v : Nat) : Option (List Prepared) :=
  (branch base ms (v,false)).bind fun lo =>
    (branch base ms (v,true)).map fun hi => lo ++ hi

/-- Plans and their projected models are shared across every candidate pivot. -/
def attempt (p : Parts) : Option (List Prepared) :=
  (cache p).bind fun ms =>
    let base := (p.1,GuardImplicationTable.build p.1)
    p.1.distinctVars.findSome? (both base ms)

def hit (qs : List Prepared) (v : Nat) : Bool := (qs.map buildBank).any fun t => live t v

private structure ExactZone (p : Parts) (forced : Clause Nat) (z : Zone) : Prop where
  located : z.1 ∈ sourceRegions p.2
  binary : ∀ r ∈ z.2.1,r.length ≤ 2
  slices : SlicesExact (localRows p.2 z.1) z.2.2
  summary : ∀ a : Nat → Bool,GuardAnchorChain.Fits forced a →
    (z.2.1.eval a = true ↔ Projects (localRows p.2 z.1) (boundary p.1.distinctVars z.1) a)

private theorem get_zone {p : Parts} {ms : List Menu} {zones : List Zone} {forced : Clause Nat}
    (report : cache p = some ms) (installed : collectAll (ms.map (zone forced)) = some zones)
    {z : Zone} (used : z ∈ zones) :
    ∃ b ∈ sourceRegions p.2,∃ m ∈ ms,cacheAt p b = some m ∧ zone forced m = some z ∧ z.1 = b := by
  obtain ⟨m,hm,got⟩ := List.mem_map.mp ((collected installed).2 z |>.mp used)
  obtain ⟨b,hb,slot⟩ := (cache_entry report m).mp hm
  exact ⟨b,hb,m,hm,slot,got,(zone_facts slot got).1⟩

private theorem exact_zone {p : Parts} {ms : List Menu} {zones : List Zone} {forced : Clause Nat}
    (report : cache p = some ms) (installed : collectAll (ms.map (zone forced)) = some zones)
    {z : Zone} (used : z ∈ zones) : ExactZone p forced z := by
  obtain ⟨b,hb,m,_,slot,got,same⟩ := get_zone report installed used
  obtain ⟨_,binary,shape,slices,exactSummary⟩ := zone_facts slot got
  refine ⟨same.symm ▸ hb,binary,⟨fun s hs => (CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ClauseMinimum.narrow_exact s).mpr (shape s hs),?_⟩,?_⟩
  · simpa only [same] using slices
  · simpa only [same] using exactSummary

private theorem cover_zone {p : Parts} {ms : List Menu} {zones : List Zone} {forced : Clause Nat}
    (report : cache p = some ms) (installed : collectAll (ms.map (zone forced)) = some zones)
    {b : Names} (hb : b ∈ sourceRegions p.2) : ∃ z ∈ zones,z.1 = b := by
  obtain ⟨m,hm,slot⟩ := cache_covers report hb
  have hm' : zone forced m ∈ ms.map (zone forced) := List.mem_map_of_mem hm
  have ok := (collected installed).1 _ hm'
  cases got : zone forced m with
  | none => simp [got] at ok
  | some z =>
    exact ⟨z,((collected installed).2 z).mpr (got ▸ hm'),(zone_facts slot got).1⟩

private theorem unique_zone {p : Parts} {ms : List Menu} {zones : List Zone} {forced : Clause Nat}
    (report : cache p = some ms) (installed : collectAll (ms.map (zone forced)) = some zones) :
    ∀ z ∈ zones,∀ t ∈ zones,∀ n ∈ z.1,n ∈ t.1 → z = t := by
  intro z hz t ht n zn tn
  obtain ⟨b,hb,m,_,slot,got,same⟩ := get_zone report installed hz
  obtain ⟨c,hc,k,_,next,found,eq⟩ := get_zone report installed ht
  have eqNames := region_agree hb hc (same ▸ zn) (eq ▸ tn)
  rw [eqNames] at slot
  have sameMenu := Option.some.inj (slot.symm.trans next)
  subst k
  exact Option.some.inj (got.symm.trans found)

private theorem branch_view_exact {p : Parts} {ms : List Menu} {zones : List Zone}
    (binary : ∀ r ∈ p.1,r.length ≤ 2) (nonempty : ∀ r ∈ p.2,r ≠ [])
    {pin : Literal Nat} (inBase : pin.1 ∈ p.1.vars) (report : cache p = some ms)
    (installed : collectAll (ms.map (zone (consequences (p.1,GuardImplicationTable.build p.1) pin))) = some zones)
    (v : Nat) :
    let q : Prepared := (assemble (p.1 ++ [[pin]]) zones,zones)
    live (buildBank q) v = true ↔
      ∃ a : Nat → Bool,(p.1 ++ p.2).eval a = true ∧ pin.eval a = true ∧ a v = true := by
  classical
  let exterior : CNF Nat := p.1 ++ [[pin]]
  let q : Prepared := (assemble exterior zones,zones)
  let forced := consequences (p.1,GuardImplicationTable.build p.1) pin
  have laws (z : Zone) (hz : z ∈ zones) : ExactZone p forced z := exact_zone report installed hz
  have binaryBase : ∀ r ∈ exterior,r.length ≤ 2 := by
    intro r hr
    rcases List.mem_append.mp hr with old | singleton
    · exact binary r old
    · obtain rfl := List.mem_singleton.mp singleton
      simp
  have binaryPhases (z : Zone) (hz : z ∈ zones) (s : CNF Nat) (hs : s ∈ z.2.2) :=
    (CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ClauseMinimum.narrow_exact s).mp
      ((laws z hz).slices.1 s hs)
  have localQuery := live_phase_query (q := q) (assembled_binary binaryBase (fun z hz => (laws z hz).binary))
    binaryPhases (unique_zone report installed) v
  apply localQuery.trans
  have exterior_eval (a : Nat → Bool) :
      exterior.eval a = true ↔ p.1.eval a = true ∧ pin.eval a = true := by
    simp [exterior,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil]
  constructor
  · rintro ⟨a,qModel,on,replay⟩
    have ⟨basePin,each⟩ := (assembled_eval exterior zones a).mp qModel
    obtain ⟨base,guard⟩ := (exterior_eval a).mp basePin
    have respect := consequences_exact binary pin base guard
    have witnesses (b : Names) (hb : b ∈ sourceRegions p.2) :
        ∃ w : Nat → Bool,(localRows p.2 b).eval w = true ∧
          (∀ n ∈ boundary p.1.distinctVars b,w n = a n) ∧ (v ∈ b → w v = a v) := by
      obtain ⟨z,hz,tag⟩ := cover_zone report installed hb
      have law := laws z hz
      by_cases owns : v ∈ b
      · obtain ⟨s,hs,phase⟩ := replay z hz (tag.symm ▸ owns)
        have localYes := (law.slices.2 a).mpr ⟨s,hs,phase⟩
        exact ⟨a,tag ▸ localYes,fun _ _ => rfl,fun _ => rfl⟩
      · obtain ⟨w,localYes,fit⟩ := (law.summary a respect).mp (each z hz)
        exact ⟨w,tag ▸ localYes,tag ▸ fit,fun h => (owns h).elim⟩
    let selected (b : Names) := if hb : b ∈ sourceRegions p.2 then (witnesses b hb).choose else a
    have selects (b : Names) (hb : b ∈ sourceRegions p.2) :
        (localRows p.2 b).eval (selected b) = true ∧
        (∀ n ∈ boundary p.1.distinctVars b,selected b n = a n) ∧ (v ∈ b → selected b v = a v) := by
      simpa only [selected,dite_eq_left hb] using (witnesses b hb).choose_spec
    obtain ⟨a',model,onBase,onRegion,elsewhere⟩ :=
      glue_regions p nonempty base selected (fun b hb => ⟨(selects b hb).1,(selects b hb).2.1⟩)
    have pinStill : pin.eval a' = true := by
      simpa only [Literal.eval,onBase pin.1 inBase] using guard
    refine ⟨a',model,pinStill,?_⟩
    by_cases inside : ∃ b ∈ sourceRegions p.2,v ∈ b
    · obtain ⟨b,hb,hv⟩ := inside
      exact (onRegion b hb v hv).trans (((selects b hb).2.2 hv).trans on)
    · exact (elsewhere v (fun b hb hv => inside ⟨b,hb,hv⟩)).trans on
  · rintro ⟨a,whole,guard,on⟩
    have base : p.1.eval a = true := (Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using whole)).1
    have respect := consequences_exact binary pin base guard
    have locals (z : Zone) : (localRows p.2 z.1).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr fun r hr =>
        (CNF.eval_eq_true_iff ..).mp whole r (List.mem_append_right p.1 (mem_local.mp hr).1)
    have summaries (z : Zone) (hz : z ∈ zones) : z.2.1.eval a = true :=
      ((laws z hz).summary a respect).mpr ⟨a,locals z,fun _ _ => rfl⟩
    exact ⟨a,(assembled_eval exterior zones a).mpr ⟨(exterior_eval a).mpr ⟨base,guard⟩,summaries⟩,on,
      fun z hz _ => ((laws z hz).slices.2 a).mp (locals z)⟩

theorem branch_exact {p : Parts} {ms : List Menu} {pin : Literal Nat} {qs : List Prepared}
    (binary : ∀ r ∈ p.1,r.length ≤ 2) (nonempty : ∀ r ∈ p.2,r ≠ [])
    (inBase : pin.1 ∈ p.1.vars) (report : cache p = some ms)
    (chosen : branch (p.1,GuardImplicationTable.build p.1) ms pin = some qs) (v : Nat) :
    hit qs v = true ↔
      ∃ a : Nat → Bool,(p.1 ++ p.2).eval a = true ∧ pin.eval a = true ∧ a v = true := by
  unfold branch at chosen
  split at chosen
  · rename_i dead
    cases chosen
    constructor
    · intro no
      simp [hit] at no
    · rintro ⟨a,whole,pins,_⟩
      have base : p.1.eval a = true := (Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using whole)).1
      exact (impossible_pin binary pin dead base pins).elim
  · obtain ⟨zones,installed,rfl⟩ := Option.map_eq_some_iff.mp chosen
    simpa [hit] using branch_view_exact binary nonempty inBase report installed v

private theorem branch_size {base : Base} {ms : List Menu} {pin : Literal Nat} {qs : List Prepared}
    (ready : branch base ms pin = some qs) : qs.length ≤ 1 := by
  unfold branch at ready
  split at ready
  · cases ready
    simp
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ready
    simp

theorem attempt_size {p : Parts} {qs : List Prepared} (ready : attempt p = some qs) :
    qs.length ≤ 2 := by
  obtain ⟨ms,_,search⟩ := Option.bind_eq_some_iff.mp ready
  obtain ⟨pivot,_,chosen⟩ := List.exists_of_findSome?_eq_some search
  obtain ⟨lo,first,second⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨hi,last,rfl⟩ := Option.map_eq_some_iff.mp second
  simpa only [List.length_append] using Nat.add_le_add (branch_size first) (branch_size last)

theorem attempt_exact {p : Parts} {qs : List Prepared}
    (binary : ∀ r ∈ p.1,r.length ≤ 2) (nonempty : ∀ r ∈ p.2,r ≠ [])
    (ready : attempt p = some qs) (v : Nat) :
    hit qs v = true ↔ ∃ a : Nat → Bool,(p.1 ++ p.2).eval a = true ∧ a v = true := by
  obtain ⟨ms,report,search⟩ := Option.bind_eq_some_iff.mp ready
  obtain ⟨pivot,used,chosen⟩ := List.exists_of_findSome?_eq_some search
  obtain ⟨lo,first,second⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨hi,last,rfl⟩ := Option.map_eq_some_iff.mp second
  have inBase := CNF.mem_distinctVars.mp used
  have expand : hit (lo ++ hi) v = true ↔ hit lo v = true ∨ hit hi v = true := by
    simp [hit,List.any_append,Bool.or_eq_true]
  rw [expand,branch_exact binary nonempty inBase report first,branch_exact binary nonempty inBase report last]
  constructor
  · rintro (⟨a,model,_,on⟩ | ⟨a,model,_,on⟩)
    · exact ⟨a,model,on⟩
    · exact ⟨a,model,on⟩
  · rintro ⟨a,model,on⟩
    cases h : a pivot
    · exact Or.inl ⟨a,model,by simp [Literal.eval,h],on⟩
    · exact Or.inr ⟨a,model,by simp [Literal.eval,h],on⟩

#print axioms branch_exact
#print axioms attempt_size
#print axioms attempt_exact

end CanonicalResidual.SeedAutarky.Compact.GuardedRegions
