import ResidualSeedAutarkyCompactBitPivot
import ResidualSeedAutarkyCompactRegionalRelease

namespace CanonicalResidual.SeedAutarky.Compact.BitPivot

open Cslib.Logic.PL
open CanonicalResidual.ConditionalHornPairs.Regional (Names Parts)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary boundary_mem region_agree)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open TwoTerminal (localRows mem_local)
open Paired.RegionalProjection
open Paired.RegionalProjection.Release (Tagged assemble outside withSlice KeepsLocks slice_query)

set_option maxRecDepth 23000
set_option maxHeartbeats 6400000

def localPlan (p : Parts) (b : Names) : Option (List (CNF Nat)) := plan (localRows p.2 b)

def atRegion (p : Parts) (b : Names) : Tagged :=
  let result := Partial.classifyLocal b (boundary p.1.distinctVars b) (localPlan p b)
  ((b,result.1),result.2)

def catalogue (p : Parts) : List Tagged := (sourceRegions p.2).map (atRegion p)

def locks (p : Parts) (b : Names) : Names :=
  Partial.locksOf b (boundary p.1.distinctVars b) (localPlan p b)

def ordinary (p : Parts) : Prepared :=
  let zones := (catalogue p).map Prod.fst
  (assemble p.1 zones,zones)

def views (p : Parts) : List Prepared :=
  let all := catalogue p
  let zones := all.map Prod.fst
  (assemble p.1 zones,zones) :: all.flatMap (withSlice p.1 zones)

def Eligible (p : Parts) (b : Names) : Prop :=
  b ∈ sourceRegions p.2 ∧ ∃ bs : List (CNF Nat),
    localPlan p b = some bs ∧ fromSlices bs (boundary p.1.distinctVars b) = none

def Permitted (p : Parts) (a : Nat → Bool) : Prop :=
  Respects p (locks p) a ∨ ∃ b,Eligible p b ∧ KeepsLocks p (locks p) b a

private theorem zone_list (p : Parts) :
    (ordinary p).2 = (sourceRegions p.2).map fun b => (atRegion p b).1 := by
  simp [ordinary,catalogue,List.map_map,Function.comp_def]

theorem zone_prepared (p : Parts) (zero : p.2.eval (fun _ => false) = true) :
    PreparedLaw p (locks p) (ordinary p) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro z hz
    rw [zone_list] at hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    exact ⟨hb,Partial.local_law zero hb _ (fun _ => plan_exact)⟩
  · intro b hb
    refine ⟨(atRegion p b).1.2,?_⟩
    rw [zone_list]
    exact List.mem_map_of_mem hb
  · intro b _
    unfold locks Partial.locksOf
    split
    · exact fun _ h => h
    · split
      · exact fun _ h => (List.not_mem_nil h).elim
      · exact fun _ h => (boundary_mem.mp h).1

theorem zones_unique {p : Parts} (z : Zone) (hz : z ∈ (ordinary p).2)
    (t : Zone) (ht : t ∈ (ordinary p).2) (n : Nat) (left : n ∈ z.1) (right : n ∈ t.1) : z = t := by
  rw [zone_list] at hz ht
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
  obtain rfl := region_agree hb hc left right
  rfl

private theorem flag_iff (p : Parts) (b : Names) :
    (atRegion p b).2 = true ↔ ∃ bs : List (CNF Nat),
      localPlan p b = some bs ∧ fromSlices bs (boundary p.1.distinctVars b) = none := by
  unfold atRegion
  cases cut : localPlan p b with
  | none => simp [Partial.classifyLocal]
  | some bs => cases h : fromSlices bs (boundary p.1.distinctVars b) <;> simp [Partial.classifyLocal,h]

private theorem flagged_slices {p : Parts} {b : Names} {bs : List (CNF Nat)}
    (cut : localPlan p b = some bs) (failed : fromSlices bs (boundary p.1.distinctVars b) = none) :
    (atRegion p b).1.2.2 = bs := by
  simp [atRegion,Partial.classifyLocal,cut,failed]

theorem views_membership (p : Parts) (q : Prepared) :
    q ∈ views p ↔ q = ordinary p ∨ ∃ b bs,
      b ∈ sourceRegions p.2 ∧ localPlan p b = some bs ∧
      fromSlices bs (boundary p.1.distinctVars b) = none ∧ ∃ s ∈ bs,
      q = (assemble p.1 (outside (ordinary p).2 b) ++ s,outside (ordinary p).2 b) := by
  change (q ∈ ordinary p :: (catalogue p).flatMap (withSlice p.1 (ordinary p).2)) ↔ _
  simp only [List.mem_cons,List.mem_flatMap]
  apply or_congr_right
  constructor
  · rintro ⟨e,he,hq⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    by_cases active : (atRegion p b).2 = true
    · obtain ⟨bs,cut,bad⟩ := (flag_iff p b).mp active
      have mine : (atRegion p b).1.1 = b := rfl
      simp only [withSlice,active,ite_true,mine,flagged_slices cut bad,List.mem_map] at hq
      obtain ⟨s,hs,eq⟩ := hq
      exact ⟨b,bs,hb,cut,bad,s,hs,eq.symm⟩
    · simp [withSlice,active] at hq
  · rintro ⟨b,bs,hb,cut,bad,s,hs,rfl⟩
    have flag := (flag_iff p b).mpr ⟨bs,cut,bad⟩
    have mine : (atRegion p b).1.1 = b := rfl
    refine ⟨atRegion p b,List.mem_map_of_mem hb,?_⟩
    simp only [withSlice,flag,ite_true,mine,flagged_slices cut bad]
    exact List.mem_map_of_mem hs

theorem views_live_exact (p : Parts) (zero : p.2.eval (fun _ => false) = true)
    (nonempty : ∀ r ∈ p.2,r ≠ []) (binary : ∀ r ∈ p.1,r.length ≤ 2) (v : Nat) :
    ((views p).map buildBank).any (fun bank => live bank v) = true ↔
      ∃ a : Nat → Bool,(p.1 ++ p.2).eval a = true ∧ Permitted p a ∧ a v = true := by
  have law := zone_prepared p zero
  rw [List.any_eq_true]
  constructor
  · rintro ⟨bank,used,hit⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp used
    rcases (views_membership p q).mp hq with rfl | ⟨b,bs,hb,cut,failed,s,hs,rfl⟩
    · obtain ⟨a,whole,pinned,on⟩ := (live_exact_with_locks law nonempty binary v).mp hit
      exact ⟨a,whole,Or.inl pinned,on⟩
    · obtain ⟨a,whole,other,on⟩ :=
        (slice_query law zones_unique (plan_exact cut) hs nonempty binary v).1 hit
      exact ⟨a,whole,Or.inr ⟨b,⟨hb,bs,cut,failed⟩,other⟩,on⟩
  · rintro ⟨a,whole,pinned,on⟩
    rcases pinned with all | ⟨b,⟨hb,bs,cut,failed⟩,other⟩
    · have listed := (views_membership p (ordinary p)).mpr (Or.inl rfl)
      exact ⟨_,List.mem_map_of_mem listed,(live_exact_with_locks law nonempty binary v).mpr ⟨a,whole,all,on⟩⟩
    · have localModel : (localRows p.2 b).eval a = true :=
        (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp whole r
          (List.mem_append_right _ (mem_local.mp hr).1)
      obtain ⟨s,hs,phase⟩ := ((plan_exact cut).2 a).mp localModel
      have listed := (views_membership p _).mpr (Or.inr ⟨b,bs,hb,cut,failed,s,hs,rfl⟩)
      exact ⟨_,List.mem_map_of_mem listed,
        (slice_query law zones_unique (plan_exact cut) hs nonempty binary v).2 a whole other on phase⟩

private theorem locks_empty_or_eligible {p : Parts} {b : Names} (hb : b ∈ sourceRegions p.2)
    (planned : ∃ bs,localPlan p b = some bs) : locks p b = [] ∨ Eligible p b := by
  obtain ⟨bs,cut⟩ := planned
  cases summary : fromSlices bs (boundary p.1.distinctVars b) with
  | none => exact Or.inr ⟨hb,bs,cut,summary⟩
  | some r => exact Or.inl (by simp [locks,Partial.locksOf,cut,summary])

/-- One unresolved projection can be expanded against the other regions' exact binary summaries. -/
theorem unrestricted_of_one_gap {p : Parts}
    (planned : ∀ b ∈ sourceRegions p.2,∃ bs,localPlan p b = some bs)
    (one : ∀ b t,Eligible p b → Eligible p t → b = t) (a : Nat → Bool) : Permitted p a := by
  by_cases h : ∃ b,Eligible p b
  · obtain ⟨b,eligible⟩ := h
    exact Or.inr ⟨b,eligible,fun t ht diff => by
      rcases locks_empty_or_eligible ht (planned t ht) with empty | bad
      · simp [empty,Off]
      · exact (diff (one t b bad eligible)).elim⟩
  · exact Or.inl (fun b hb => by
      rcases locks_empty_or_eligible hb (planned b hb) with empty | bad
      · simp [empty,Off]
      · exact (h ⟨b,bad⟩).elim)

#print axioms views_membership
#print axioms views_live_exact
#print axioms unrestricted_of_one_gap

end CanonicalResidual.SeedAutarky.Compact.BitPivot
