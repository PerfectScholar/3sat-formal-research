import ResidualSeedAutarkyCompactBitPivotRegions

namespace CanonicalResidual.SeedAutarky.Compact.BitPivot

open Cslib.Logic.PL
open CanonicalResidual.ConditionalHornPairs.Regional (Names Parts)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open Paired.RegionalProjection
open Paired.RegionalProjection.Release (outside assemble KeepsLocks slice_query)
open TwoTerminal (mem_local)

set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

def loneZone : List Names → Option Names
  | [b] => some b
  | _ => none

def joinBase (base : CNF Nat) (phases : List (CNF Nat)) : List Prepared :=
  phases.map fun s => (base ++ s,[])

/-- At a lone region no exterior projection is needed. -/
def direct (p : Parts) : Option (List Prepared) :=
  (loneZone (sourceRegions p.2)).bind fun b => (localPlan p b).map (joinBase p.1)

def queryViews (p : Parts) : List Prepared :=
  match direct p with
  | some qs => qs
  | none => views p

theorem lone_zone_iff {xs : List Names} {b : Names} : loneZone xs = some b ↔ xs = [b] := by
  cases xs with
  | nil => simp [loneZone]
  | cons x rest => cases rest <;> simp [loneZone]

theorem direct_iff {p : Parts} {qs : List Prepared} :
    direct p = some qs ↔ ∃ b bs,sourceRegions p.2 = [b] ∧ localPlan p b = some bs ∧
      qs = joinBase p.1 bs := by
  simp only [direct,Option.bind_eq_some_iff,Option.map_eq_some_iff,lone_zone_iff]
  constructor
  · rintro ⟨b,h,bs,localChosen,rfl⟩
    exact ⟨b,bs,h,localChosen,rfl⟩
  · rintro ⟨b,bs,h,localChosen,rfl⟩
    exact ⟨b,h,bs,localChosen,rfl⟩

theorem queryViews_live_exact (p : Parts) (zero : p.2.eval (fun _ => false) = true)
    (nonempty : ∀ r ∈ p.2,r ≠ []) (binary : ∀ r ∈ p.1,r.length ≤ 2) (v : Nat) :
    ((queryViews p).map buildBank).any (fun bank => live bank v) = true ↔
      ∃ a : Nat → Bool,(p.1 ++ p.2).eval a = true ∧ Permitted p a ∧ a v = true := by
  cases h : direct p with
  | none => simpa only [queryViews,h] using views_live_exact p zero nonempty binary v
  | some qs =>
    obtain ⟨b,bs,one,pick,rfl⟩ := direct_iff.mp h
    have outsideNone : outside (ordinary p).2 b = [] := by
      simp [ordinary,catalogue,one,outside,atRegion]
    have everyone (t : Names) (ht : t ∈ sourceRegions p.2) : t = b := by
      rw [one] at ht
      exact List.mem_singleton.mp ht
    have allowed (a : Nat → Bool) : Permitted p a :=
      unrestricted_of_one_gap (fun t ht => ⟨bs,by simpa only [everyone t ht] using pick⟩)
        (fun t u ht hu => (everyone t ht.1).trans (everyone u hu.1).symm) a
    have query {s : CNF Nat} (hs : s ∈ bs) :=
      slice_query (zone_prepared p zero) zones_unique (plan_exact pick) hs nonempty binary v
    simp only [queryViews,h,List.any_eq_true,joinBase,List.map_map,List.mem_map]
    constructor
    · rintro ⟨_,⟨s,inside,rfl⟩,ok⟩
      have folded := (query inside).1
      simp only [outsideNone,assemble,List.map_nil,List.flatten_nil,List.append_nil] at folded
      obtain ⟨a,whole,_,on⟩ := folded ok
      exact ⟨a,whole,allowed a,on⟩
    · rintro ⟨a,whole,_,on⟩
      have inBody : (TwoTerminal.localRows p.2 b).eval a = true :=
        (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp whole r
          (List.mem_append_right _ (mem_local.mp hr).1)
      obtain ⟨s,inside,model⟩ := ((plan_exact pick).2 a).mp inBody
      have folded := (query inside).2
      simp only [outsideNone,assemble,List.map_nil,List.flatten_nil,List.append_nil] at folded
      exact ⟨_,⟨s,inside,rfl⟩,folded a whole (fun t ht diff => (diff (everyone t ht)).elim) on model⟩

#print axioms lone_zone_iff
#print axioms direct_iff
#print axioms queryViews_live_exact

end CanonicalResidual.SeedAutarky.Compact.BitPivot
