import ResidualSeedAutarkyCompactRegionalBank

namespace CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxRecDepth 13000
set_option maxHeartbeats 2100000

/-- A query must replay one local phase when its rail lies in a listed zone. -/
def QueryPhases (zones : List Zone) (a : Nat → Bool) (v : Nat) : Prop :=
  ∀ z ∈ zones, v ∈ z.1 → ∃ s ∈ z.2.2,s.eval a = true

private theorem query_unit_exact {f : CNF Nat} (binary : ∀ r ∈ f,r.length ≤ 2) (v : Nat) :
    ClauseMinimum.live (GuardImplicationTable.build f) (v,true) = true ↔
      ∃ a, f.eval a = true ∧ a v = true := by
  simpa [ClauseMinimum.live] using ImplicationCover.check_model binary [(v,true)]

theorem live_phase_query {q : Prepared} (binary : ∀ r ∈ q.1,r.length ≤ 2)
    (phaseBinary : ∀ z ∈ q.2,∀ s ∈ z.2.2,∀ r ∈ s,r.length ≤ 2)
    (unique : ∀ z ∈ q.2,∀ t ∈ q.2,∀ n ∈ z.1,n ∈ t.1 → z = t) (v : Nat) :
    live (buildBank q) v = true ↔
      ∃ a : Nat → Bool,q.1.eval a = true ∧ a v = true ∧ QueryPhases q.2 a v := by
  let test : Zone → Bool := fun z => z.1.contains v
  have same : owner (buildBank q).2 v = (q.2.find? test).map (phasePanel q.1) := by
    simp only [owner,buildBank,List.find?_map]
    rfl
  cases picked : q.2.find? test with
  | none =>
    rw [live,same,picked,Option.map_none,Option.elim_none,show (buildBank q).1 =
      GuardImplicationTable.build q.1 from rfl,query_unit_exact binary]
    constructor
    · rintro ⟨a,model,on⟩
      refine ⟨a,model,on,?_⟩
      intro z hz hv
      exact ((List.find?_eq_none.mp picked z hz) (List.contains_iff_mem.mpr hv)).elim
    · rintro ⟨a,model,on,_⟩
      exact ⟨a,model,on⟩
  | some z =>
    have hz := List.mem_of_find?_eq_some picked
    have hasRail : v ∈ z.1 := List.contains_iff_mem.mp (List.find?_some (p := test) picked)
    have whole (s : CNF Nat) (hs : s ∈ z.2.2) : ∀ r ∈ q.1 ++ s,r.length ≤ 2 :=
      fun r hr => (List.mem_append.mp hr).elim (binary r) (phaseBinary z hz s hs r)
    rw [live,same,picked,Option.map_some,Option.elim_some,phasePanel,List.any_eq_true]
    constructor
    · rintro ⟨o,ho,yes⟩
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ho
      obtain ⟨a,model,on⟩ := (query_unit_exact (whole s hs) v).mp yes
      rw [CNF.eval_append,Bool.and_eq_true] at model
      refine ⟨a,model.1,on,?_⟩
      intro t ht hv
      obtain rfl := unique z hz t ht v hasRail hv
      exact ⟨s,hs,model.2⟩
    · rintro ⟨a,model,on,locals⟩
      obtain ⟨s,hs,phase⟩ := locals z hz hasRail
      exact ⟨_,List.mem_map_of_mem hs,(query_unit_exact (whole s hs) v).mpr
        ⟨a,by simp [CNF.eval_append,model,phase],on⟩⟩

#print axioms live_phase_query

end CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection
