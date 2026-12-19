import ResidualProbeSharedSeedPairStarNative
import ResidualProbeSharedSeedPairEdgeCoverage

/-! An unbounded number of incident pairs can share the same exact decision. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Star.Coverage

open Cslib.Logic.PL Cslib.Complexity
open PairCover.Coverage (six)
open Edge.Coverage (full4 full5 clique_boundary)
open Pivot (Exact drop neighbors)

def fan (k : Nat) : Edges := (edges full5) ++ (List.range k).map fun i => (4,5+i)

theorem fan_drop (k : Nat) : drop (fan k) [4] = edges full4 := by
  have clique : drop (edges full5) [4] = edges full4 := by decide
  have leaves : ((List.range k).map fun i => (4,5+i)).filter
      (fun e => !([4].contains e.1 || [4].contains e.2)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e used
    obtain ⟨member,keep⟩ := List.mem_filter.mp used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    simp at keep
  rw [fan,drop,List.filter_append,leaves,List.append_nil]
  exact clique

theorem removed_count (k : Nat) : (fan k).length - (drop (fan k) [4]).length = k+4 := by
  rw [fan_drop,fan,List.length_append,List.length_map,List.length_range]
  change (10+k) - 6 = k+4
  omega

theorem old_entry_misses (k : Nat) : Edge.minimum (fan k) = none := by
  cases h : Edge.minimum (fan k) with
  | none => rfl
  | some n =>
    have base := ready_mono (a := edges full5) (b := fan k)
      (fun _ h => List.mem_append_left _ h) (ready_of_minimum.mp ⟨n,h⟩)
    obtain ⟨d,yes⟩ := ready_of_minimum.mpr base
    rw [clique_boundary.2.1] at yes
    cases yes

theorem clique_center : atStar (edges full5) 4 = some 4 := by
  have trimmed : drop (edges full5) [4] = edges full4 := by decide
  have tips : neighbors (edges full5) 4 = [0,1,2,3] := by decide
  have emptied : drop (edges full5) [0,1,2,3] = [] := by decide
  have zero : Edge.minimum [] = some 0 := by decide
  simp [atStar,forceCost,trimmed,tips,emptied,zero,clique_boundary.1]

private theorem fan_center_present (k : Nat) : 4 ∈ vertices (fan k) :=
  vertices_iff.mpr ⟨(0,4),List.mem_append_left _ (by decide),Or.inr rfl⟩

private theorem fan_relaxed_ready (k : Nat) : ready (drop (fan k) [4]) := by
  rw [fan_drop]
  exact ready_of_minimum.mp ⟨3,clique_boundary.1⟩

theorem fan_exact (k : Nat) : Exact (fan k) 4 := by
  have inside : (4 : Nat) ∈ vertices (edges full5) := by decide
  have clique := at_star_exact inside clique_center
  have relaxed : Edge.minimum (drop (fan k) [4]) = some 3 := by rw [fan_drop,clique_boundary.1]
  obtain ⟨⟨s,within,_,hit,count⟩,_⟩ := Pivot.force_exact (force := [4])
    (by simp) (by simpa using fan_center_present k) (Edge.minimum_exact relaxed)
  exact ⟨⟨s,within,hit,count⟩,fun t covers =>
    clique.2 t (fun e he => covers e (List.mem_append_left _ he))⟩

theorem fan_center_cost (k : Nat) : atStar (fan k) 4 = some 4 := by
  obtain ⟨n,value⟩ := at_star_available (fan_relaxed_ready k)
  have result := at_star_exact (fan_center_present k) value
  obtain ⟨s,_,cover,size⟩ := result.1
  obtain ⟨t,_,hit,count⟩ := (fan_exact k).1
  have eq : n = 4 := Nat.le_antisymm (count ▸ result.2 t hit) (size ▸ (fan_exact k).2 s cover)
  simpa [eq] using value

theorem fan_discovered (k : Nat) : localMinimum (fan k) = some 4 := by
  cases h : localMinimum (fan k) with
  | none =>
    exact (((local_none _).mp h).2 4 (fan_center_present k) (fan_relaxed_ready k)).elim
  | some n =>
    have result := local_exact h
    obtain ⟨s,_,cover,size⟩ := result.1
    obtain ⟨t,_,hit,count⟩ := (fan_exact k).1
    have eq : n = 4 := Nat.le_antisymm (count ▸ result.2 t hit) (size ▸ (fan_exact k).2 s cover)
    simp [eq]

theorem clique_minimum : minimum (edges full5) = some 4 := by
  have one : Components.split (edges full5) = [edges full5] := by decide +kernel
  have result := fan_discovered 0
  simp only [fan,List.range_zero,List.map_nil,List.append_nil] at result
  simp [minimum,one,result,Components.sumCosts]

theorem guarded_clique : attempt (grouped full5 six 3,(full5,six)) = some false ∧
    attempt (grouped full5 six 4,(full5,six)) = some true := by
  have trimmed : normalized (full5,six) = full5 := by decide
  have forced : singles full5 = [] := by decide
  have clean : residual full5 [] = full5 := by decide
  have pair : pairOnly full5 = true := by decide
  have notEmpty : full5.any List.isEmpty = false := by decide
  have three : (grouped full5 six 3).2.2 = 3 := rfl
  have four : (grouped full5 six 4).2.2 = 4 := rfl
  constructor <;> simp [attempt,three,four,within,trimmed,forced,clean,pair,notEmpty,clique_minimum]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Star.Coverage
